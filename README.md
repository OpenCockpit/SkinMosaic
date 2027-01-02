# SkinMosaic - Next generation Enigma2 skin design

SkinMosaic is a skin design kit for enigma2 system and plugin skins providing:
- **Mosaic**, a high level language a skin is written in, with shared building blocks that live in one place and are reused by all plugins;
- **an offline compiler**, `ymlcompile`, that compiles a skin into the plain, flat XML enigma2 loads.
- **`ymlhtml`** (prototype), that turns the screens of a skin into HTML: a page of its own to look at (`ymlhtml skin.yml Setup -o dir`), or with `--live` the
  screens of the whole skin as files that a page which knows the receiver fills with what the box shows (WebRemoteCockpit).
- **`ymlcheck`**, all checks of a skin in one command, for after a change: `ymlcheck MovieCockpit` (or `.`, or `all`) compiles the skin beside `rel`, compares
  every screen with git (`--rev`, default `HEAD`; `--changes` lists what has changed in them) and reports double widgets, missing pictures, unused sources, old
  names in the docs, layout problems, and screens and widgets the code does not know. What was wrong before is marked; the exit code is 1 if there is a problem.
- **`ymlusers`**, which code uses the screens: `ymlusers MovieCockpit` lists the screens nobody asks for and the widgets no class provides,
  `ymlusers CinemaSkinCockpit PinInput` prints all about a screen (the classes, when they ask for it, where they are opened, their widgets), `-o FILE` writes the
  list of all screens (`.md` or `.json`). It reads the sources of enigma2 and of the plugins next to SkinMosaic, and the plugins of the box.

## The mosaic skin design concept

A screen is not a list of pixel coordinates but a mosaic: it is cut into rows and columns, and every piece of it - a title bar, a list, a
progress bar, a picture - sits in a cell and is placed relative to that cell. You say how the screen is divided (`rows: [65, 130, "*"]`, a
`spacing`, a `padding`) and what goes into each cell; the compiler works out the positions. Change the height of one row or the width of
one column and everything next to it moves along, in every screen that uses the same piece. Screens, bodies and parts are tiles of
their own: a body gets the size of its place as `$width` and `$height` and lays itself out inside it, so the same body fits a large and a
small screen. enigma2 sees none of this: the compiled `skin.xml` is the same flat XML with absolute positions it always loads.

Refer to the wiki for detailed information.

## Wiki
- https://github.com/OpenCockpit/SkinMosaic/wiki
