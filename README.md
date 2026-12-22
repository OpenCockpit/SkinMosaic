# SkinMosaic - Next generation Enigma2 skin design

SkinMosaic is a skin design kit for enigma2 system and plugin skins providing:
- **Mosaic**, a high level language a skin is written in, with shared building blocks that live in one place and are reused by all plugins;
- **an offline compiler**, `ymlcompile`, that compiles a skin into the plain, flat XML enigma2 loads.
- **`ymlhtml`** (prototype), that turns the screens of a skin into HTML: a page of its own to look at (`ymlhtml skin.yml Setup -o dir`), or with `--live` the
  screens of the whole skin as files that a page which knows the receiver fills with what the box shows (WebRemoteCockpit).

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
