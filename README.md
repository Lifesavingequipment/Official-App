# IRB finish timing – officials' app

Finish timing for IRB racing at surf lifesaving carnivals.
A Raspberry Pi Pico in the timing box reads the beach buttons and keeps the times. A Raspberry Pi 5 in the
kit runs the officials' app, which phones, tablets and TVs open over the kit's Wi-Fi hotspot
(`http://timing.local:8080`).

| File | Goes on | What it is |
|---|---|---|
| `officials_app.py` | the Pi | The officials' app server (port 8080): timing box link, results, LiveHeats, Wi-Fi, email, updates |
| `web/` | the Pi | The screens: `index.html`, `app.css`, `app.js`, plus the QR code library, font and a keep-awake video |
| `main.py` | the timing box (Pico) | Reads the buttons and keeps the times – the app installs it over USB |
| `pi_install.sh` | the Pi | One-time setup: installs the app as a service that starts by itself |
| `VERSION.json` | – | Tells the kits the newest versions (made by `release.py`) |
| `release.py` | – | Writes `VERSION.json` for a release |

## Setting up a Pi
```
curl -fsSL https://raw.githubusercontent.com/Lifesavingequipment/official-app/main/pi_install.sh | bash
```

## Updating a kit
On the timing desk: **System › Updates**. With the owner lock on, the owner unlocks first.
The app downloads every file listed in `VERSION.json` into a holding folder, checks each fingerprint,
keeps the set it replaces in `Old/`, then swaps the whole set in and restarts. It won't update during a race. **Go back** puts the previous version back.

## Releasing a new version
1. Change `officials_app.py` / `web/` (raise `APP_VERSION`) and/or `main.py` (raise its `"fw"` version).
2. `python3 release.py "What changed" ...` – writes `VERSION.json`.
3. Commit and push to `main`.

Race results, names and settings live in `timing_data/` on the Pi and are never uploaded here.
