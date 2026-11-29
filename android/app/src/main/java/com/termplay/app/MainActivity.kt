package com.termplay.app

import android.Manifest
import android.content.ComponentName
import android.content.pm.PackageManager
import android.graphics.Bitmap
import android.os.Build
import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.BackHandler
import androidx.activity.compose.rememberLauncherForActivityResult
import androidx.activity.compose.setContent
import androidx.activity.result.contract.ActivityResultContracts
import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.animateColorAsState
import androidx.compose.animation.core.tween
import androidx.compose.animation.slideInVertically
import androidx.compose.animation.slideOutVertically
import androidx.compose.foundation.Image
import androidx.compose.foundation.background
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.aspectRatio
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.text.BasicTextField
import androidx.compose.material3.Slider
import androidx.compose.material3.SliderDefaults
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableFloatStateOf
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableLongStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.produceState
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Brush
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.SolidColor
import androidx.compose.ui.graphics.asImageBitmap
import androidx.compose.ui.layout.ContentScale
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import androidx.core.content.ContextCompat
import androidx.media3.common.C
import androidx.media3.common.MediaItem
import androidx.media3.common.Player
import androidx.media3.session.MediaController
import androidx.media3.session.SessionToken
import com.google.common.util.concurrent.ListenableFuture
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch

// ---------- colours: the same minimal look as termplay in Termux
val Black = Color(0xFF000000)
val White = Color(0xFFF5F5F5)
val Grey = Color(0xFFBEBEBE)
val Dim = Color(0xFF8C8C8C)
val Dark = Color(0xFF4E4E4E)
val Panel = Color(0xFF111111)
val Mono = FontFamily.Monospace

/** What the screen shows about the player. Updated by the music service. */
class PlayerUi {
    var controller by mutableStateOf<MediaController?>(null)
    var isPlaying by mutableStateOf(false)
    var hasItem by mutableStateOf(false)
    var title by mutableStateOf("")
    var artist by mutableStateOf("")
    var mediaId by mutableStateOf<String?>(null)
    var artUri by mutableStateOf<String?>(null)
    var duration by mutableLongStateOf(0L)
    var shuffle by mutableStateOf(false)
    var repeat by mutableIntStateOf(Player.REPEAT_MODE_OFF)

    val isLive: Boolean get() = mediaId?.startsWith("http") == true

    /** The key used to load the cover: the song itself, or the station logo. */
    val coverKey: String? get() = if (isLive) artUri else mediaId

    private val listener = object : Player.Listener {
        override fun onEvents(player: Player, events: Player.Events) = sync(player)
    }

    fun attach(c: MediaController) {
        controller = c
        c.addListener(listener)
        sync(c)
    }

    fun detach() {
        controller?.removeListener(listener)
        controller = null
    }

    private fun sync(p: Player) {
        isPlaying = p.isPlaying
        hasItem = p.currentMediaItem != null
        title = p.mediaMetadata.title?.toString() ?: ""
        artist = p.mediaMetadata.artist?.toString() ?: ""
        mediaId = p.currentMediaItem?.mediaId
        artUri = p.mediaMetadata.artworkUri?.toString()
        duration = if (p.duration == C.TIME_UNSET) 0L else p.duration
        shuffle = p.shuffleModeEnabled
        repeat = p.repeatMode
    }

    fun playList(items: List<MediaItem>, start: Int, shuffled: Boolean = false) {
        controller?.run {
            shuffleModeEnabled = shuffled
            setMediaItems(items, start, 0)
            prepare()
            play()
        }
    }

    fun toggle() = controller?.run { if (isPlaying) pause() else play() }
    fun next() = controller?.seekToNextMediaItem()
    fun previous() = controller?.seekToPreviousMediaItem()
    fun seekTo(ms: Long) = controller?.seekTo(ms)
    fun toggleShuffle() = controller?.run { shuffleModeEnabled = !shuffleModeEnabled }
    fun cycleRepeat() = controller?.run {
        repeatMode = when (repeatMode) {
            Player.REPEAT_MODE_OFF -> Player.REPEAT_MODE_ALL
            Player.REPEAT_MODE_ALL -> Player.REPEAT_MODE_ONE
            else -> Player.REPEAT_MODE_OFF
        }
    }
}

class MainActivity : ComponentActivity() {
    private val ui = PlayerUi()
    private var future: ListenableFuture<MediaController>? = null

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        setContent { App(ui) }
    }

    override fun onStart() {
        super.onStart()
        val token = SessionToken(this, ComponentName(this, PlaybackService::class.java))
        val f = MediaController.Builder(this, token).buildAsync()
        future = f
        f.addListener({ runCatching { ui.attach(f.get()) } }, ContextCompat.getMainExecutor(this))
    }

    override fun onStop() {
        ui.detach()
        future?.let { MediaController.releaseFuture(it) }
        future = null
        super.onStop()
    }
}

private fun neededPermissions(): Array<String> =
    if (Build.VERSION.SDK_INT >= 33)
        arrayOf(Manifest.permission.READ_MEDIA_AUDIO, Manifest.permission.POST_NOTIFICATIONS)
    else arrayOf(Manifest.permission.READ_EXTERNAL_STORAGE)

// ====================================================================== the app

@Composable
fun App(ui: PlayerUi) {
    val context = LocalContext.current
    val audioPermission = neededPermissions()[0]
    var allowed by remember {
        mutableStateOf(ContextCompat.checkSelfPermission(context, audioPermission) == PackageManager.PERMISSION_GRANTED)
    }
    val ask = rememberLauncherForActivityResult(ActivityResultContracts.RequestMultiplePermissions()) {
        allowed = it[audioPermission] == true
    }
    var tab by remember { mutableIntStateOf(0) }
    var full by remember { mutableStateOf(false) }

    Box(Modifier.fillMaxSize().background(Black)) {
        Column(Modifier.fillMaxSize().padding(top = 28.dp)) {
            Header(tab) { tab = it }
            Box(Modifier.weight(1f)) {
                when {
                    tab == 1 -> RadioScreen(ui)
                    !allowed -> AskPermission { ask.launch(neededPermissions()) }
                    else -> MusicScreen(ui)
                }
            }
            if (ui.hasItem) MiniPlayer(ui) { full = true }
        }
        AnimatedVisibility(
            visible = full && ui.hasItem,
            enter = slideInVertically(tween(280)) { it },
            exit = slideOutVertically(tween(220)) { it },
        ) {
            FullPlayer(ui) { full = false }
        }
    }
}

@Composable
fun Header(tab: Int, onTab: (Int) -> Unit) {
    Row(Modifier.fillMaxWidth().padding(horizontal = 20.dp), verticalAlignment = Alignment.Bottom) {
        Text("termplay", color = White, fontFamily = Mono, fontWeight = FontWeight.Bold, fontSize = 26.sp)
        Spacer(Modifier.weight(1f))
        listOf("музыка", "радио").forEachIndexed { i, name ->
            Text(name, color = if (i == tab) White else Dark, fontFamily = Mono,
                fontWeight = if (i == tab) FontWeight.Bold else FontWeight.Normal,
                modifier = Modifier.clickable { onTab(i) }.padding(start = 14.dp, bottom = 4.dp))
        }
    }
    Box(Modifier.fillMaxWidth().padding(horizontal = 20.dp, vertical = 10.dp).height(1.dp).background(Dark))
}

@Composable
fun AskPermission(onAsk: () -> Unit) {
    Column(Modifier.fillMaxSize().padding(20.dp), verticalArrangement = Arrangement.Center) {
        Text("чтобы показать твою музыку, нужно разрешение", color = Grey, fontFamily = Mono)
        Spacer(Modifier.height(16.dp))
        Text("› разрешить доступ к музыке", color = White, fontFamily = Mono, fontWeight = FontWeight.Bold,
            modifier = Modifier.clickable(onClick = onAsk).padding(vertical = 12.dp))
    }
}

// ====================================================================== music

@Composable
fun MusicScreen(ui: PlayerUi) {
    val context = LocalContext.current
    val songs by produceState(initialValue = emptyList<Song>()) {
        value = kotlinx.coroutines.withContext(kotlinx.coroutines.Dispatchers.IO) { loadSongs(context) }
    }
    var query by remember { mutableStateOf("") }
    val shown = remember(songs, query) {
        if (query.isBlank()) songs
        else songs.filter { it.title.contains(query, true) || it.artist.contains(query, true) || it.album.contains(query, true) }
    }
    Column {
        SearchField(query, "поиск по музыке") { query = it }
        Row(Modifier.padding(horizontal = 20.dp, vertical = 6.dp)) {
            Action("▶ играть всё") { if (shown.isNotEmpty()) ui.playList(shown.map { it.toMediaItem() }, 0) }
            Spacer(Modifier.width(18.dp))
            Action("⤮ вперемешку") {
                if (shown.isNotEmpty()) ui.playList(shown.map { it.toMediaItem() }, shown.indices.random(), shuffled = true)
            }
            Spacer(Modifier.weight(1f))
            Text("${shown.size}", color = Dark, fontFamily = Mono, fontSize = 13.sp)
        }
        LazyColumn(Modifier.fillMaxSize()) {
            itemsIndexed(shown, key = { _, s -> s.id }) { i, song ->
                ListRow(
                    coverKey = song.uri.toString(), title = song.title, subtitle = song.artist,
                    chosen = ui.mediaId == song.uri.toString(),
                ) { ui.playList(shown.map { it.toMediaItem() }, i) }
            }
            if (songs.isEmpty()) item {
                Text("на телефоне не нашлось музыки", color = Dark, fontFamily = Mono,
                    modifier = Modifier.padding(20.dp))
            }
        }
    }
}

@Composable
fun SearchField(value: String, hint: String, onChange: (String) -> Unit) {
    Box(Modifier.fillMaxWidth().padding(horizontal = 20.dp, vertical = 4.dp)
        .clip(RoundedCornerShape(8.dp)).background(Panel).padding(horizontal = 14.dp, vertical = 11.dp)) {
        if (value.isEmpty()) Text("⌕  $hint", color = Dark, fontFamily = Mono)
        BasicTextField(
            value = value, onValueChange = onChange, singleLine = true,
            textStyle = TextStyle(color = White, fontFamily = Mono, fontSize = 15.sp),
            cursorBrush = SolidColor(White),
            modifier = Modifier.fillMaxWidth(),
        )
    }
}

@Composable
fun Action(label: String, onClick: () -> Unit) {
    Text(label, color = Grey, fontFamily = Mono, fontSize = 14.sp,
        modifier = Modifier.clickable(onClick = onClick).padding(vertical = 8.dp))
}

@Composable
fun Cover(key: String?, sizeDp: Int, corner: Int = 4, placeholder: String = "♪") {
    val context = LocalContext.current
    val px = (sizeDp * context.resources.displayMetrics.density).toInt().coerceIn(64, 900)
    val bitmap by produceState<Bitmap?>(initialValue = null, key, px) { value = Covers.load(context, key, px) }
    Box(Modifier.size(sizeDp.dp).clip(RoundedCornerShape(corner.dp)).background(Color(0xFF161616)),
        contentAlignment = Alignment.Center) {
        val b = bitmap
        if (b != null) Image(b.asImageBitmap(), null, contentScale = ContentScale.Crop, modifier = Modifier.fillMaxSize())
        else Text(placeholder, color = Dark, fontFamily = Mono, fontSize = (sizeDp / 3).coerceIn(12, 64).sp)
    }
}

@Composable
fun ListRow(coverKey: String?, title: String, subtitle: String, chosen: Boolean, onClick: () -> Unit) {
    Row(Modifier.fillMaxWidth().clickable(onClick = onClick).padding(horizontal = 20.dp, vertical = 8.dp),
        verticalAlignment = Alignment.CenterVertically) {
        Cover(coverKey, 48)
        Spacer(Modifier.width(14.dp))
        Column(Modifier.weight(1f)) {
            Text(title, color = if (chosen) White else Grey, fontFamily = Mono,
                fontWeight = if (chosen) FontWeight.Bold else FontWeight.Normal,
                maxLines = 1, overflow = TextOverflow.Ellipsis)
            Text(subtitle, color = if (chosen) Dim else Dark, fontFamily = Mono, fontSize = 12.sp,
                maxLines = 1, overflow = TextOverflow.Ellipsis)
        }
        if (chosen) Text("♪", color = White, fontFamily = Mono)
    }
}

// ====================================================================== radio

@Composable
fun RadioScreen(ui: PlayerUi) {
    var genre by remember { mutableStateOf<Genre?>(null) }
    var russia by remember { mutableStateOf(false) }
    var stations by remember { mutableStateOf<List<Station>>(emptyList()) }
    var status by remember { mutableStateOf("") }
    val scope = rememberCoroutineScope()

    fun open(g: Genre) {
        genre = g
        stations = emptyList()
        status = "ищу станции…"
        scope.launch {
            status = try {
                stations = radioSearch(g.tag, g.country.ifBlank { if (russia) "RU" else "" })
                if (stations.isEmpty()) "ничего не нашлось" else ""
            } catch (e: Exception) {
                "нет интернета?\n${e.message ?: ""}"
            }
        }
    }

    val g = genre
    if (g == null) {
        LazyColumn(Modifier.fillMaxSize()) {
            item {
                Row(Modifier.padding(horizontal = 20.dp)) {
                    Action("◍ страна: " + if (russia) "только россия" else "все") { russia = !russia }
                }
            }
            items(GENRES) { item ->
                Text("#  " + item.label + if (item.country.isNotBlank()) "  · россия" else "",
                    color = Grey, fontFamily = Mono,
                    modifier = Modifier.fillMaxWidth().clickable { open(item) }
                        .padding(horizontal = 20.dp, vertical = 13.dp))
            }
        }
    } else {
        BackHandler { genre = null }
        Column {
            Row(Modifier.padding(horizontal = 20.dp), verticalAlignment = Alignment.CenterVertically) {
                Action("‹ жанры") { genre = null }
                Spacer(Modifier.width(14.dp))
                Text(g.label, color = White, fontFamily = Mono, fontWeight = FontWeight.Bold)
            }
            if (status.isNotBlank()) Text(status, color = Dim, fontFamily = Mono, modifier = Modifier.padding(20.dp))
            LazyColumn(Modifier.fillMaxSize()) {
                itemsIndexed(stations) { i, st ->
                    ListRow(
                        coverKey = st.favicon.ifBlank { null }, title = st.name,
                        subtitle = listOf(st.country, st.tags).filter { it.isNotBlank() }.joinToString(" · "),
                        chosen = ui.mediaId == st.url,
                    ) { ui.playList(stations.map { it.toMediaItem() }, i) }
                }
            }
        }
    }
}

// ====================================================================== players

@Composable
fun MiniPlayer(ui: PlayerUi, onOpen: () -> Unit) {
    Column(Modifier.fillMaxWidth().background(Black)) {
        Box(Modifier.fillMaxWidth().height(1.dp).background(Dark))
        Row(Modifier.fillMaxWidth().clickable(onClick = onOpen).padding(horizontal = 20.dp, vertical = 10.dp),
            verticalAlignment = Alignment.CenterVertically) {
            Cover(ui.coverKey, 44)
            Spacer(Modifier.width(12.dp))
            Column(Modifier.weight(1f)) {
                Text(ui.title, color = White, fontFamily = Mono, fontWeight = FontWeight.Bold,
                    maxLines = 1, overflow = TextOverflow.Ellipsis)
                Text(ui.artist, color = Dim, fontFamily = Mono, fontSize = 12.sp,
                    maxLines = 1, overflow = TextOverflow.Ellipsis)
            }
            Symbol(if (ui.isPlaying) "❚❚" else "▶", White) { ui.toggle() }
            Symbol("▶|", Grey) { ui.next() }
        }
    }
}

@Composable
fun Symbol(label: String, color: Color, size: Int = 18, onClick: () -> Unit) {
    Text(label, color = color, fontFamily = Mono, fontSize = size.sp, textAlign = TextAlign.Center,
        modifier = Modifier.clip(RoundedCornerShape(50)).clickable(onClick = onClick)
            .padding(horizontal = 12.dp, vertical = 8.dp))
}

private fun time(ms: Long): String {
    val s = (ms / 1000).coerceAtLeast(0)
    return "%d:%02d".format(s / 60, s % 60)
}

@Composable
fun FullPlayer(ui: PlayerUi, onClose: () -> Unit) {
    BackHandler(onBack = onClose)
    val context = LocalContext.current
    val bitmap by produceState<Bitmap?>(initialValue = null, ui.coverKey) { value = Covers.load(context, ui.coverKey, 900) }
    val accentTarget by produceState(initialValue = Color(0xFFE8E8E8), bitmap) { value = Covers.accent(bitmap) }
    val accent by animateColorAsState(accentTarget, tween(600), label = "accent")

    // where the song is now (asked from the player a few times a second)
    var position by remember { mutableLongStateOf(0L) }
    var dragging by remember { mutableStateOf(false) }
    var dragValue by remember { mutableFloatStateOf(0f) }
    LaunchedEffect(ui.controller) {
        while (true) {
            if (!dragging) position = ui.controller?.currentPosition ?: 0L
            delay(300)
        }
    }

    Column(
        Modifier.fillMaxSize()
            .background(Brush.verticalGradient(listOf(accent.copy(alpha = 0.35f), Black, Black)))
            .clickable(enabled = false) {}
            .padding(top = 28.dp, start = 24.dp, end = 24.dp, bottom = 24.dp),
        horizontalAlignment = Alignment.CenterHorizontally,
    ) {
        Row(Modifier.fillMaxWidth(), verticalAlignment = Alignment.CenterVertically) {
            Symbol("⌄", White, 22, onClose)
            Spacer(Modifier.weight(1f))
            Text(if (ui.isLive) "радио" else "сейчас играет", color = Grey, fontFamily = Mono, fontSize = 13.sp)
            Spacer(Modifier.weight(1f))
            Spacer(Modifier.width(44.dp))
        }
        Spacer(Modifier.height(24.dp))
        Box(Modifier.fillMaxWidth().aspectRatio(1f).clip(RoundedCornerShape(14.dp)).background(Panel),
            contentAlignment = Alignment.Center) {
            val b = bitmap
            if (b != null) Image(b.asImageBitmap(), null, contentScale = ContentScale.Crop, modifier = Modifier.fillMaxSize())
            else Text("♪", color = Dark, fontFamily = Mono, fontSize = 64.sp)
        }
        Spacer(Modifier.height(28.dp))
        Text(ui.title, color = White, fontFamily = Mono, fontWeight = FontWeight.Bold, fontSize = 20.sp,
            maxLines = 2, overflow = TextOverflow.Ellipsis, textAlign = TextAlign.Center)
        Spacer(Modifier.height(6.dp))
        Text(ui.artist, color = Dim, fontFamily = Mono, maxLines = 1, overflow = TextOverflow.Ellipsis)
        Spacer(Modifier.height(22.dp))

        if (ui.isLive) {
            Text("● в эфире", color = accent, fontFamily = Mono, modifier = Modifier.padding(vertical = 18.dp))
        } else {
            val duration = ui.duration.coerceAtLeast(1L)
            val frac = if (dragging) dragValue else (position.toFloat() / duration).coerceIn(0f, 1f)
            Slider(
                value = frac,
                onValueChange = { dragging = true; dragValue = it },
                onValueChangeFinished = {
                    ui.seekTo((dragValue * duration).toLong())
                    position = (dragValue * duration).toLong()
                    dragging = false
                },
                colors = SliderDefaults.colors(
                    thumbColor = White, activeTrackColor = accent, inactiveTrackColor = Dark,
                ),
            )
            Row(Modifier.fillMaxWidth()) {
                Text(time((frac * duration).toLong()), color = Dim, fontFamily = Mono, fontSize = 12.sp)
                Spacer(Modifier.weight(1f))
                Text(time(ui.duration), color = Dim, fontFamily = Mono, fontSize = 12.sp)
            }
        }
        Spacer(Modifier.height(18.dp))
        Row(Modifier.fillMaxWidth(), horizontalArrangement = Arrangement.SpaceEvenly,
            verticalAlignment = Alignment.CenterVertically) {
            if (!ui.isLive) Symbol(if (ui.repeat == Player.REPEAT_MODE_ONE) "⟲¹" else "⟲",
                if (ui.repeat == Player.REPEAT_MODE_OFF) Dark else accent, 20) { ui.cycleRepeat() }
            Symbol("|◀", White, 22) { ui.previous() }
            Box(Modifier.size(68.dp).clip(RoundedCornerShape(50)).background(White).clickable { ui.toggle() },
                contentAlignment = Alignment.Center) {
                Text(if (ui.isPlaying) "❚❚" else "▶", color = Black, fontFamily = Mono, fontSize = 24.sp,
                    fontWeight = FontWeight.Bold)
            }
            Symbol("▶|", White, 22) { ui.next() }
            if (!ui.isLive) Symbol("⤮", if (ui.shuffle) accent else Dark, 20) { ui.toggleShuffle() }
        }
    }
}
