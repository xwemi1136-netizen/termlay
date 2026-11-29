package com.termplay.app

import android.Manifest
import android.content.ContentUris
import android.content.Context
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.media.MediaPlayer
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.provider.MediaStore
import android.util.Size
import androidx.activity.ComponentActivity
import androidx.activity.compose.rememberLauncherForActivityResult
import androidx.activity.compose.setContent
import androidx.activity.result.contract.ActivityResultContracts
import androidx.compose.foundation.Image
import androidx.compose.foundation.background
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.DisposableEffect
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.produceState
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.asImageBitmap
import androidx.compose.ui.layout.ContentScale
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.core.content.ContextCompat
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.withContext

// ---------- colours: the same minimal black-and-white look as termplay in Termux
private val Black = Color(0xFF000000)
private val White = Color(0xFFF5F5F5)
private val Grey = Color(0xFFBEBEBE)
private val Dim = Color(0xFF8C8C8C)
private val Dark = Color(0xFF4E4E4E)
private val Mono = FontFamily.Monospace

/** One song found on the phone. */
data class Song(val id: Long, val title: String, val artist: String, val uri: Uri, val durationMs: Long)

/** All music on the phone, A to Z (Android keeps this list for every app). */
fun loadSongs(context: Context): List<Song> {
    val songs = mutableListOf<Song>()
    val columns = arrayOf(
        MediaStore.Audio.Media._ID,
        MediaStore.Audio.Media.TITLE,
        MediaStore.Audio.Media.ARTIST,
        MediaStore.Audio.Media.DURATION,
    )
    context.contentResolver.query(
        MediaStore.Audio.Media.EXTERNAL_CONTENT_URI, columns,
        "${MediaStore.Audio.Media.IS_MUSIC} != 0", null,
        "${MediaStore.Audio.Media.TITLE} COLLATE NOCASE ASC",
    )?.use { c ->
        val idCol = c.getColumnIndexOrThrow(MediaStore.Audio.Media._ID)
        val titleCol = c.getColumnIndexOrThrow(MediaStore.Audio.Media.TITLE)
        val artistCol = c.getColumnIndexOrThrow(MediaStore.Audio.Media.ARTIST)
        val durCol = c.getColumnIndexOrThrow(MediaStore.Audio.Media.DURATION)
        while (c.moveToNext()) {
            val id = c.getLong(idCol)
            val artist = c.getString(artistCol)
            songs += Song(
                id = id,
                title = c.getString(titleCol) ?: "без названия",
                artist = if (artist == null || artist == "<unknown>") "неизвестный исполнитель" else artist,
                uri = ContentUris.withAppendedId(MediaStore.Audio.Media.EXTERNAL_CONTENT_URI, id),
                durationMs = c.getLong(durCol),
            )
        }
    }
    return songs
}

/** The cover inside a song file, or null. */
fun loadCover(context: Context, uri: Uri, px: Int): Bitmap? = try {
    if (Build.VERSION.SDK_INT >= 29) context.contentResolver.loadThumbnail(uri, Size(px, px), null) else null
} catch (e: Exception) {
    null
}

/** A tiny music player: plays one song after another. */
class Player(private val context: Context) {
    private var mp: MediaPlayer? = null
    var songs: List<Song> = emptyList()
    var index by mutableIntStateOf(-1)
    var playing by mutableStateOf(false)

    val current: Song? get() = songs.getOrNull(index)

    fun play(i: Int) {
        if (i !in songs.indices) return
        mp?.release()
        index = i
        mp = MediaPlayer().apply {
            setDataSource(context, songs[i].uri)
            setOnCompletionListener { next() }
            prepare()
            start()
        }
        playing = true
    }

    fun toggle() {
        val m = mp ?: return
        if (m.isPlaying) m.pause() else m.start()
        playing = m.isPlaying
    }

    fun next() = play(if (index + 1 < songs.size) index + 1 else 0)
    fun previous() = play(if (index > 0) index - 1 else songs.lastIndex)

    fun release() {
        mp?.release()
        mp = null
    }
}

class MainActivity : ComponentActivity() {
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        setContent { App() }
    }
}

private fun musicPermission() =
    if (Build.VERSION.SDK_INT >= 33) Manifest.permission.READ_MEDIA_AUDIO
    else Manifest.permission.READ_EXTERNAL_STORAGE

@Composable
fun App() {
    val context = LocalContext.current
    var allowed by remember {
        mutableStateOf(
            ContextCompat.checkSelfPermission(context, musicPermission()) == PackageManager.PERMISSION_GRANTED
        )
    }
    val ask = rememberLauncherForActivityResult(ActivityResultContracts.RequestPermission()) { allowed = it }
    val player = remember { Player(context) }
    DisposableEffect(Unit) { onDispose { player.release() } }

    Column(Modifier.fillMaxSize().background(Black).padding(top = 28.dp)) {
        Text("termplay", color = White, fontFamily = Mono, fontWeight = FontWeight.Bold, fontSize = 26.sp,
            modifier = Modifier.padding(horizontal = 20.dp))
        if (!allowed) {
            Column(Modifier.fillMaxSize().padding(20.dp), verticalArrangement = Arrangement.Center) {
                Text("чтобы показать твою музыку, нужно разрешение", color = Grey, fontFamily = Mono)
                Spacer(Modifier.height(16.dp))
                Text("› разрешить доступ к музыке", color = White, fontFamily = Mono, fontWeight = FontWeight.Bold,
                    modifier = Modifier.clickable { ask.launch(musicPermission()) }.padding(vertical = 12.dp))
            }
            return@Column
        }
        val songs by produceState(initialValue = emptyList<Song>()) {
            value = withContext(Dispatchers.IO) { loadSongs(context) }
        }
        LaunchedEffect(songs) { player.songs = songs }
        Text("моя музыка · ${songs.size} песен", color = Dim, fontFamily = Mono, fontSize = 13.sp,
            modifier = Modifier.padding(horizontal = 20.dp, vertical = 4.dp))
        Box(Modifier.fillMaxWidth().padding(horizontal = 20.dp, vertical = 8.dp).height(1.dp).background(Dark))
        LazyColumn(Modifier.weight(1f)) {
            itemsIndexed(songs, key = { _, s -> s.id }) { i, song ->
                SongRow(song, chosen = i == player.index) { player.play(i) }
            }
        }
        player.current?.let { NowPlaying(it, player) }
    }
}

@Composable
fun Cover(song: Song, sizeDp: Int) {
    val context = LocalContext.current
    val bitmap by produceState<Bitmap?>(initialValue = null, song.id) {
        value = withContext(Dispatchers.IO) { loadCover(context, song.uri, 256) }
    }
    Box(Modifier.size(sizeDp.dp).clip(RoundedCornerShape(4.dp)).background(Color(0xFF161616)),
        contentAlignment = Alignment.Center) {
        val b = bitmap
        if (b != null) {
            Image(b.asImageBitmap(), contentDescription = null, contentScale = ContentScale.Crop,
                modifier = Modifier.fillMaxSize())
        } else {
            Text("♪", color = Dark, fontFamily = Mono)
        }
    }
}

@Composable
fun SongRow(song: Song, chosen: Boolean, onClick: () -> Unit) {
    Row(Modifier.fillMaxWidth().clickable(onClick = onClick).padding(horizontal = 20.dp, vertical = 8.dp),
        verticalAlignment = Alignment.CenterVertically) {
        Cover(song, 48)
        Spacer(Modifier.width(14.dp))
        Column(Modifier.weight(1f)) {
            Text(song.title, color = if (chosen) White else Grey, fontFamily = Mono,
                fontWeight = if (chosen) FontWeight.Bold else FontWeight.Normal,
                maxLines = 1, overflow = TextOverflow.Ellipsis)
            Text(song.artist, color = if (chosen) Dim else Dark, fontFamily = Mono, fontSize = 12.sp,
                maxLines = 1, overflow = TextOverflow.Ellipsis)
        }
    }
}

@Composable
fun NowPlaying(song: Song, player: Player) {
    Column(Modifier.fillMaxWidth().background(Black)) {
        Box(Modifier.fillMaxWidth().height(1.dp).background(Dark))
        Row(Modifier.fillMaxWidth().padding(horizontal = 20.dp, vertical = 12.dp),
            verticalAlignment = Alignment.CenterVertically) {
            Cover(song, 44)
            Spacer(Modifier.width(12.dp))
            Column(Modifier.weight(1f)) {
                Text(song.title, color = White, fontFamily = Mono, fontWeight = FontWeight.Bold,
                    maxLines = 1, overflow = TextOverflow.Ellipsis)
                Text(song.artist, color = Dim, fontFamily = Mono, fontSize = 12.sp,
                    maxLines = 1, overflow = TextOverflow.Ellipsis)
            }
            Button("|◀") { player.previous() }
            Button(if (player.playing) "❚❚" else "▶") { player.toggle() }
            Button("▶|") { player.next() }
        }
    }
}

@Composable
fun Button(label: String, onClick: () -> Unit) {
    Text(label, color = White, fontFamily = Mono, fontSize = 18.sp,
        modifier = Modifier.clickable(onClick = onClick).padding(horizontal = 10.dp, vertical = 8.dp))
}
