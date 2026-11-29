# termplay

Видео, музыка, интернет-радио и пульт для Spotify прямо в терминале (Termux).

## Установка (один раз)

```sh
pkg update
pkg install python ffmpeg mpv git
termux-setup-storage
git clone https://github.com/xwemi1136-netizen/termlay
cd termlay
```

**Обновить до новой версии:**
```sh
cd ~/termlay && git pull
```

## ▶ Меню (самое простое)

```sh
python termplay.py
```

Откроется меню: нажимай на пункты **пальцем** или выбирай **стрелками** и **Enter**. Там есть папки телефона, радио (с жанрами, поиском и избранным), Spotify и настройки. В плеере внизу экрана есть кнопки: `|<` `<<` `>||` `>>` `>|` `-` `+` `X`.

**Короткая команда:** чтобы запускать просто словом `tp`, один раз выполни:
```sh
echo "alias tp='python ~/termlay/termplay.py'" >> ~/.bashrc && source ~/.bashrc
```

## 🎬 Видео и 🎵 музыка

```sh
python termplay.py ~/storage/downloads/video.mp4      # одно видео
python termplay.py ~/storage/music/song.mp3           # одна песня
python termplay.py ~/storage/music                    # вся папка подряд
python termplay.py ~/storage/music --shuffle          # папка вперемешку
```

У песен показываются обложка, название, исполнитель и цветной эквалайзер.

## 📻 Радио

```sh
python termplay.py --radio            # популярная поп-музыка
python termplay.py --radio rock       # по жанру: rock, jazz, lofi, dance, russian, chillout, classical…
python termplay.py --radio "Европа"   # или по названию станции
```

Появится список станций: напиши номер и нажми Enter. Клавиши `n` / `p` переключают станцию.

## 🟢 Spotify (пульт)

Музыка играет в обычном приложении Spotify, а termplay показывает обложку и название песни и управляет воспроизведением: пауза, следующая/предыдущая, громкость, перемешивание. Нужен Spotify **Premium**.

### Настройка (один раз, ~3 минуты)

1. Открой в браузере https://developer.spotify.com/dashboard и войди своим аккаунтом Spotify.
2. Нажми **Create app** и заполни:
   - **App name:** `termplay`
   - **App description:** `terminal remote`
   - **Redirect URIs:** `http://127.0.0.1:8888/callback` → нажми **Add**
   - В **Which API/SDKs are you planning to use?** отметь **Web API**
   - Поставь галочку согласия с правилами и нажми **Save**.
3. Открой созданное приложение → **Settings** → скопируй **Client ID**.
   На той же странице открой вкладку **User Management** и добавь **свой email** от Spotify (и имя). Без этого Spotify может не пускать.
   Важно: приложение нужно создать **тем же аккаунтом**, где есть **Premium**. Если Premium только что купили, Spotify может «увидеть» его через несколько часов.
   (Client **secret** не нужен, никому его не показывай.)
4. В Termux:
   ```sh
   python termplay.py --spotify
   ```
   Вставь Client ID, откроется браузер: нажми **Agree / Принять**. Готово!

Дальше просто запускай `python termplay.py --spotify`. Включи песню в приложении Spotify, и она появится на экране.

Выйти из аккаунта: `python termplay.py --spotify-logout`

## Клавиши

| клавиша | действие |
|---|---|
| `пробел` | пауза / продолжить |
| `←` / `→` | перемотка на 10 секунд (в Spotify: пред./след. трек) |
| `n` / `p` | следующий / предыдущий трек или станция |
| `+` / `-` (или `↑` / `↓`) | громкость |
| `s` | перемешать (Spotify) |
| `q` | выход |

## Настройки

| опция | что делает |
|---|---|
| `--mode color` | цветная картинка (по умолчанию) |
| `--mode gray` | чёрно-белая |
| `--mode ascii` | из символов `.:-=+*#%@` |
| `--width 50` | ограничить ширину: меньше = быстрее на слабых телефонах |
| `--no-audio` | без звука |

## Советы

- **Сведи пальцы** на экране Termux (мельче шрифт), чтобы картинка стала чётче.
- Если видео тормозит, используй `--width 50` или меньше.
