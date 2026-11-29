#!/usr/bin/env python3
"""Run before pushing a new version: writes VERSION.json (versions, every file's fingerprint, what's new).
   python3 release.py "What changed" "Another change"
A kit reads VERSION.json to offer the update, downloads every file listed under "files", checks each fingerprint,
and only then swaps the whole set in. "sha256" (the server file alone) is kept for kits older than v1.37."""
import hashlib, json, re, sys, os, glob
here = os.path.dirname(os.path.abspath(__file__))
sha = lambda b: hashlib.sha256(b).hexdigest()
app = open(os.path.join(here, "officials_app.py"), "rb").read()
ver = re.search(rb'APP_VERSION = "([^"]+)"', app).group(1).decode()
files = {"officials_app.py": sha(app)}
for f in sorted(glob.glob(os.path.join(here, "web", "*"))):
    if os.path.isfile(f):
        files["web/" + os.path.basename(f)] = sha(open(f, "rb").read())
pico_src = open(os.path.join(here, "main.py"), "rb").read()
pico = re.search(rb'"fw": "([^"]+)"', pico_src).group(1).decode()
notes = sys.argv[1:] or ["Improvements and fixes"]
json.dump({"app": ver, "pico": pico, "sha256": files["officials_app.py"], "files": files,
           "pico_sha256": sha(pico_src), "notes": notes},
          open(os.path.join(here, "VERSION.json"), "w"), indent=1)
print("VERSION.json: app v%s (%d file%s), Pico v%s" % (ver, len(files), "" if len(files) == 1 else "s", pico))
