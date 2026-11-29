package com.termplay.app

import android.content.ContentUris
import android.content.Context
import android.graphics.Bitmap
import android.graphics.BitmapFactory
import android.net.Uri
import android.os.Build
import android.provider.MediaStore
import android.util.LruCache
import android.util.Size
import androidx.compose.ui.graphics.Color
import androidx.media3.common.MediaItem
import androidx.media3.common.MediaMetadata
import androidx.palette.graphics.Palette
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.withContext
import org.json.JSONArray
import java.net.HttpURLConnection
import java.net.URL
import java.net.URLEncoder

// ---------------------------------------------------------------- songs on the phone

data class Song(
    val id: Long,
    val title: String,
    val artist: String,
    val album: String,
    val albumId: Long,
    val durationMs: Long,
) {
    val uri: Uri get() = ContentUris.withAppendedId(MediaStore.Audio.Media.EXTERNAL_CONTENT_URI, id)

    fun toMediaItem(): MediaItem = MediaItem.Builder()
        .setMediaId(uri.toString())
        .setUri(uri)
        .setMediaMetadata(
            MediaMetadata.Builder()
                .setTitle(title)
                .setArtist(artist)
                .setAlbumTitle(album)
                // the cover for the notification and the lock screen
                .setArtworkUri(Uri.parse("content://media/external/audio/albumart/$albumId"))
                .build()
        )
        .build()
}

/** All music on the phone, A to Z. */
fun loadSongs(context: Context): List<Song> {
    val songs = mutableListOf<Song>()
    val columns = arrayOf(
        MediaStore.Audio.Media._ID, MediaStore.Audio.Media.TITLE, MediaStore.Audio.Media.ARTIST,
        MediaStore.Audio.Media.ALBUM, MediaStore.Audio.Media.ALBUM_ID, MediaStore.Audio.Media.DURATION,
    )
    context.contentResolver.query(
        MediaStore.Audio.Media.EXTERNAL_CONTENT_URI, columns,
        "${MediaStore.Audio.Media.IS_MUSIC} != 0", null,
        "${MediaStore.Audio.Media.TITLE} COLLATE NOCASE ASC",
    )?.use { c ->
        while (c.moveToNext()) {
            val artist = c.getString(2)
            songs += Song(
                id = c.getLong(0),
                title = c.getString(1) ?: "без названия",
                artist = if (artist == null || artist == "<unknown>") "неизвестный исполнитель" else artist,
                album = c.getString(3) ?: "",
                albumId = c.getLong(4),
                durationMs = c.getLong(5),
            )
        }
    }
    return songs
}

// ---------------------------------------------------------------- radio (radio-browser.info)

data class Station(
    val name: String,
    val url: String,
    val country: String,
    val tags: String,
    val favicon: String,
) {
    fun toMediaItem(): MediaItem = MediaItem.Builder()
        .setMediaId(url)
        .setUri(url)
        .setMediaMetadata(
            MediaMetadata.Builder()
                .setTitle(name)
                .setArtist(listOf(country, tags).filter { it.isNotBlank() }.joinToString(" · "))
                .apply { if (favicon.isNotBlank()) setArtworkUri(Uri.parse(favicon)) }
                .build()
        )
        .build()
}

data class Genre(val label: String, val tag: String, val country: String = "")

val GENRES = listOf(
    Genre("популярное", ""), Genre("поп", "pop"), Genre("рок", "rock"), Genre("пост-панк", "post-punk"),
    Genre("русский рок", "rock", "RU"), Genre("русский пост-панк", "post-punk", "RU"),
    Genre("русские хиты", "pop", "RU"), Genre("darkwave", "darkwave"), Genre("new wave", "new wave"),
    Genre("lo-fi", "lofi"), Genre("джаз", "jazz"), Genre("хип-хоп", "hip-hop"),
    Genre("электроника", "electronic"), Genre("танцевальная", "dance"), Genre("чилаут", "chillout"),
    Genre("метал", "metal"), Genre("инди", "indie"), Genre("классика", "classical"), Genre("новости", "news"),
)

private val RADIO_HOSTS = listOf(
    "de1.api.radio-browser.info", "de2.api.radio-browser.info",
    "fi1.api.radio-browser.info", "all.api.radio-browser.info",
)

/** Popular working stations for a genre (and maybe one country). Throws if there is no internet. */
suspend fun radioSearch(tag: String, country: String): List<Station> = withContext(Dispatchers.IO) {
    var lastError: Exception? = null
    for (host in RADIO_HOSTS) {
        try {
            val params = buildString {
                append("limit=60&order=clickcount&reverse=true&hidebroken=true")
                if (tag.isNotBlank()) append("&tag=").append(URLEncoder.encode(tag, "UTF-8"))
                if (country.isNotBlank()) append("&countrycode=").append(country)
            }
            val conn = URL("https://$host/json/stations/search?$params").openConnection() as HttpURLConnection
            conn.connectTimeout = 8000
            conn.readTimeout = 8000
            conn.setRequestProperty("User-Agent", "termplay-android/0.2")
            val text = conn.inputStream.bufferedReader().use { it.readText() }
            val arr = JSONArray(text)
            return@withContext (0 until arr.length()).map { arr.getJSONObject(it) }
                .filter { it.optString("url_resolved").isNotBlank() }
                .map {
                    Station(
                        name = it.optString("name").trim(),
                        url = it.optString("url_resolved"),
                        country = it.optString("country"),
                        tags = it.optString("tags").split(",").take(3).joinToString(", "),
                        favicon = it.optString("favicon"),
                    )
                }
        } catch (e: Exception) {
            lastError = e
        }
    }
    throw lastError ?: IllegalStateException("нет ответа")
}

// ---------------------------------------------------------------- pictures

object Covers {
    private val cache = LruCache<String, Bitmap>(150)

    /** A cover from a song (content://…) or from the internet (https://…), or null. */
    suspend fun load(context: Context, key: String?, px: Int): Bitmap? {
        if (key.isNullOrBlank()) return null
        val cacheKey = "$key@$px"
        cache.get(cacheKey)?.let { return it }
        val bitmap = withContext(Dispatchers.IO) {
            try {
                if (key.startsWith("http")) {
                    val conn = URL(key).openConnection() as HttpURLConnection
                    conn.connectTimeout = 5000
                    conn.readTimeout = 5000
                    conn.setRequestProperty("User-Agent", "termplay-android/0.2")
                    conn.inputStream.use { BitmapFactory.decodeStream(it) }
                        ?.let { Bitmap.createScaledBitmap(it, px, px, true) }
                } else if (Build.VERSION.SDK_INT >= 29) {
                    context.contentResolver.loadThumbnail(Uri.parse(key), Size(px, px), null)
                } else {
                    context.contentResolver.openInputStream(Uri.parse(key))?.use { BitmapFactory.decodeStream(it) }
                }
            } catch (e: Exception) {
                null
            }
        }
        bitmap?.let { cache.put(cacheKey, it) }
        return bitmap
    }

    /** The brightest colourful tone of a cover (for the background and the slider). */
    suspend fun accent(bitmap: Bitmap?): Color = withContext(Dispatchers.Default) {
        if (bitmap == null) return@withContext Color(0xFFE8E8E8)
        val p = Palette.from(bitmap).generate()
        val rgb = p.vibrantSwatch?.rgb ?: p.lightVibrantSwatch?.rgb ?: p.dominantSwatch?.rgb
            ?: return@withContext Color(0xFFE8E8E8)
        val c = Color(rgb)
        val hi = maxOf(c.red, c.green, c.blue).coerceAtLeast(0.01f)
        val k = (0.92f / hi).coerceAtMost(3f) // bright enough to read on black
        Color((c.red * k).coerceAtMost(1f), (c.green * k).coerceAtMost(1f), (c.blue * k).coerceAtMost(1f))
    }
}
