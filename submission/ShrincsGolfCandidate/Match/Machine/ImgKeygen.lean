import ShrincsGolfCandidate.Match.Machine.Img

/-! The keygen image decodes its packed table at startup. The decoder occupies two unused blocks,
`hout_node_c1` and `rep_nodem`, preserving the addresses of the tree routines. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

def CODE_kg_start : List (BitVec 32) := [
  0x2b50006f#32, 0x00300513#32, 0x00000593#32, 0x00050637#32, 0xfff00693#32, 0xfff00713#32, 0x08010813#32, 0x060010ef#32, 0x000502b7#32, 0x00051e63#32,
  0x0402b023#32, 0x0402b423#32, 0x0402b823#32, 0x0602b023#32, 0x0602b423#32, 0x0602b823#32, 0x0402b603#32, 0x0482b683#32, 0x0502b703#32, 0x0602b783#32,
  0x0682b803#32, 0x0702b883#32, 0x40002537#32, 0x90050513#32, 0x00151513#32, 0x00000593#32, 0x2b1000ef#32, 0x00063283#32, 0x02503023#32, 0x00863283#32,
  0x02503423#32, 0x00100293#32, 0x00000513#32, 0x00000073#32]
def CODE_ms_far : List (BitVec 32) := [
  0x0000006f#32, 0x0000006f#32, 0x0000006f#32, 0x0000006f#32]
def CODE_ms_go : List (BitVec 32) := [
  0x0184b283#32, 0xfe0296e3#32, 0x04a9bc23#32, 0x1440006f#32, 0x06813483#32, 0x0184b283#32, 0xfc029ee3#32, 0x1f80006f#32, 0x06813483#32, 0x0184b283#32,
  0xfc0298e3#32, 0x1600006f#32, 0x0184b283#32, 0xfc0294e3#32, 0x0684b303#32, 0x4e80006f#32]
def CODE_ms_search : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x06a13423#32, 0x00050493#32, 0x00058993#32, 0x00060913#32, 0x00053a03#32, 0x00853a83#32,
  0x01053b83#32, 0x00110b37#32, 0x000b0293#32, 0x00128337#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x0056e2b7#32, 0x00d96337#32, 0x0002b023#32,
  0x0002b423#32, 0x0002b823#32, 0x0002bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x04028293#32, 0xfc62eee3#32, 0x00100413#32,
  0x020b0c13#32, 0x01c0006f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32, 0x05447063#32, 0x0104b303#32, 0x106cfa63#32, 0x018c3383#32, 0x00039e63#32,
  0x008c3283#32, 0x0012f293#32, 0x00141413#32, 0x00540433#32, 0x04048493#32, 0xfcdff06f#32, 0x015000ef#32, 0x00100313#32, 0x02640263#32, 0x031000ef#32,
  0x00c0006f#32, 0x0d5cfe63#32, 0x538000ef#32, 0x594000ef#32, 0xfffc8513#32, 0x061000ef#32, 0xfb9ff06f#32, 0xeb5ff06f#32, 0x06b9bc23#32, 0x00200413#32,
  0x00200d93#32, 0x01b41663#32, 0x001d9d93#32, 0x04048493#32, 0x00541293#32, 0x005b02b3#32, 0x0002bc83#32, 0x688000ef#32, 0x08089c63#32, 0x00140413#32,
  0x001a1293#32, 0xfc546ce3#32, 0xe99ff06f#32, 0x00200413#32, 0x00200d93#32, 0x01b41663#32, 0x001d9d93#32, 0x04048493#32, 0x444000ef#32, 0x00541293#32,
  0x00598fb3#32, 0x018fb383#32, 0x00139e13#32, 0x007e0e33#32, 0x003e1e13#32, 0x01c68e33#32, 0x000e3703#32, 0x008e3783#32, 0x010e3803#32, 0x00efb023#32,
  0x00ffb423#32, 0x000fb823#32, 0x03447263#32, 0x00641293#32, 0x005982b3#32, 0x03081313#32, 0x03035313#32, 0x0062bc23#32, 0x02081313#32, 0x03035313#32,
  0x0262bc23#32, 0x00140413#32, 0x001a1293#32, 0xf85468e3#32, 0x00100513#32, 0x39c0006f#32, 0xe01ff06f#32, 0x00100413#32, 0x01447863#32, 0x00141413#32,
  0x04048493#32, 0xff5ff06f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32, 0x015cf863#32, 0x438000ef#32, 0x494000ef#32, 0xff5ff06f#32, 0x019c3423#32,
  0x001282b7#32, 0x00000d13#32, 0x01a2b023#32, 0x00828293#32, 0x001d0d13#32, 0xff9d6ae3#32, 0x21c0006f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32,
  0x0104b283#32, 0x065cf663#32, 0x018c3383#32, 0x04039a63#32, 0x008c3283#32, 0x00641313#32, 0x006b0333#32, 0x00833383#32, 0x02833e03#32, 0x01c38eb3#32,
  0x05d2f463#32, 0x0012d513#32, 0x0012f313#32, 0x00030463#32, 0x000e0393#32, 0x00756863#32, 0x00128293#32, 0x005c3423#32, 0xfb9ff06f#32, 0x00141413#32,
  0x00640433#32, 0x04048493#32, 0x6dc000ef#32, 0xfa5ff06f#32, 0x664000ef#32, 0x688000ef#32, 0x3f8000ef#32, 0xf95ff06f#32, 0x019c3423#32, 0x00641293#32,
  0x005b02b3#32, 0x0002b283#32, 0x00118337#32, 0x00329293#32, 0x005302b3#32, 0x00033023#32, 0x00830313#32, 0xfe536ce3#32, 0x2dc000ef#32, 0x000c8293#32,
  0x001c9313#32, 0x01930333#32, 0x00331313#32, 0x00668333#32, 0x00118fb7#32, 0x0017ef37#32, 0x003c9393#32, 0x007f0f33#32, 0x02028863#32, 0xfe830313#32,
  0xff8f0f13#32, 0x01033383#32, 0x03039e13#32, 0x02de5e13#32, 0x01cf8e33#32, 0x000e3e83#32, 0x01df3023#32, 0x005e3023#32, 0xfff28293#32, 0xfd5ff06f#32,
  0x00000d13#32, 0x0684b303#32, 0x00141293#32, 0x006292b3#32, 0x0784b303#32, 0x006282b3#32, 0x0002bd83#32, 0x020d9d93#32, 0x020ddd93#32, 0x0e0d8c63#32,
  0x00100713#32, 0x400000ef#32, 0xfffd8513#32, 0x00000593#32, 0x260000ef#32, 0x00000f93#32, 0x00141293#32, 0x0142f463#32, 0x0584bf83#32, 0x00053f03#32,
  0x01ff7f33#32, 0x003f1f13#32, 0x0012e293#32, 0x0684b303#32, 0x006292b3#32, 0x0784b303#32, 0x006282b3#32, 0x01e282b3#32, 0x0002b283#32, 0x02029293#32,
  0x0202d293#32, 0x06513823#32, 0x07013383#32, 0x06038863#32, 0x0104b283#32, 0x065d0463#32, 0xfffd8513#32, 0xfff38593#32, 0x01059313#32, 0x00656333#32,
  0x08613023#32, 0x00359293#32, 0x00120337#32, 0x005302b3#32, 0x0002b283#32, 0x1e4000ef#32, 0x0105b303#32, 0x03035313#32, 0x06613823#32, 0xfff28313#32,
  0x00029a63#32, 0x208000ef#32, 0x08013603#32, 0x29c000ef#32, 0xfffc8313#32, 0x001282b7#32, 0x003d1393#32, 0x007282b3#32, 0x0062b023#32, 0x001d0d13#32,
  0xf91ff06f#32, 0x00000713#32, 0x334000ef#32, 0x0104b283#32, 0x005d0e63#32, 0xfffd8513#32, 0x00000593#32, 0x18c000ef#32, 0x01053d83#32, 0x030ddd93#32,
  0xf0dff06f#32, 0x380000ef#32, 0x164000ef#32, 0x00000f93#32, 0x00147293#32, 0x00028663#32, 0x01447463#32, 0x0184bf83#32, 0x0284b303#32, 0x006412b3#32,
  0x0384b303#32, 0x006282b3#32, 0x003f9313#32, 0x00628333#32, 0x0002b023#32, 0x00828293#32, 0xfe537ce3#32, 0x03000713#32, 0x0384b783#32, 0x001285b7#32,
  0x003d1613#32, 0x00c58633#32, 0x02c5f863#32, 0x0005b503#32, 0x00858593#32, 0x00151293#32, 0x00a282b3#32, 0x00329293#32, 0x005682b3#32, 0x0102b283#32,
  0x0302d293#32, 0xfc029ee3#32, 0x210000ef#32, 0xfd5ff06f#32, 0x00147293#32, 0x00140413#32, 0xd00288e3#32, 0xfff40413#32, 0x00145413#32, 0xfc048493#32,
  0x00100293#32, 0xd45414e3#32, 0xb11ff06f#32, 0x00141293#32, 0x006292b3#32, 0x0784b303#32, 0x006282b3#32, 0x0002bd83#32, 0x020d9d93#32, 0x020ddd93#32,
  0x00000513#32, 0x060d8263#32, 0xfffd8513#32, 0x00000593#32, 0x0a8000ef#32, 0x00053f03#32, 0x0584bf83#32, 0x01ff7f33#32, 0x003f1f13#32, 0x00300293#32,
  0x0684b303#32, 0x006292b3#32, 0x0784b303#32, 0x006282b3#32, 0x01e282b3#32, 0x0002b283#32, 0x02029293#32, 0x0202d293#32, 0xfff28593#32, 0x06b9bc23#32,
  0xfffd8313#32, 0x0469bc23#32, 0x01053d83#32, 0x030ddd93#32, 0xfa0280e3#32, 0xbe5ff06f#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32,
  0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x05813d03#32, 0x06013d83#32, 0x09010113#32,
  0x00008067#32]
def CODE_ms_base : List (BitVec 32) := [
  0x0084b283#32, 0x028282b3#32, 0x0004b303#32, 0x006286b3#32, 0x00008067#32]
def CODE_ms_kids : List (BitVec 32) := [
  0x0484be03#32, 0x00141e93#32, 0x03ce8eb3#32, 0x0404b303#32, 0x006e8eb3#32, 0x00151313#32, 0x00a30533#32, 0x00351513#32, 0x00ae8533#32, 0x00159313#32,
  0x00b305b3#32, 0x00359593#32, 0x00be85b3#32, 0x01c585b3#32, 0x00008067#32]
def CODE_ms_hjoin : List (BitVec 32) := [
  0x06113c23#32, 0x00053603#32, 0x00853683#32, 0x00000713#32, 0x0005b783#32, 0x0085b803#32, 0x00000893#32, 0x01041513#32, 0x0304b283#32, 0x00550533#32,
  0x00090593#32, 0x420000ef#32, 0x3e8000ef#32, 0x07813083#32, 0x00008067#32]
def CODE_ms_htip : List (BitVec 32) := [
  0x06113c23#32, 0x00641313#32, 0x00698333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32, 0x02033783#32, 0x02833803#32, 0x03033883#32, 0x021c9393#32,
  0x0304b503#32, 0x00750533#32, 0x00090593#32, 0x000b9863#32, 0x01041313#32, 0x00650533#32, 0x0100006f#32, 0x41440333#32, 0x03031313#32, 0x0065e5b3#32,
  0x3c0000ef#32, 0x388000ef#32, 0x07813083#32, 0x00008067#32]
def CODE_ms_append : List (BitVec 32) := [
  0x0084b283#32, 0x028282b3#32, 0x0004b303#32, 0x006286b3#32, 0x001c9293#32, 0x019282b3#32, 0x00329293#32, 0x005682b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x001c8c93#32, 0x019c3023#32, 0x00008067#32]
def CODE_ms_link : List (BitVec 32) := [
  0x00151293#32, 0x00a282b3#32, 0x00329293#32, 0x005682b3#32, 0x0002bf03#32, 0x01ff7f33#32, 0x003f1f13#32, 0x0284b303#32, 0x00641333#32, 0x00f30333#32,
  0x01e30333#32, 0x00150513#32, 0x02051e93#32, 0x00033383#32, 0x00039863#32, 0x00aee3b3#32, 0x00733023#32, 0x00008067#32, 0x0203de13#32, 0xfffe0e13#32,
  0x001e1293#32, 0x01c282b3#32, 0x00329293#32, 0x005682b3#32, 0x00e51533#32, 0x0102be03#32, 0x00ae6e33#32, 0x01c2b823#32, 0x02039393#32, 0x0203d393#32,
  0x01d3e3b3#32, 0x00733023#32, 0x00008067#32]
def CODE_ms_mark : List (BitVec 32) := [
  0x06113c23#32, 0xe55ff0ef#32, 0x07813083#32, 0x001182b7#32, 0x003d9313#32, 0x006282b3#32, 0xff82b283#32, 0x00120fb7#32, 0x40e00733#32, 0x04028463#32,
  0xfff28313#32, 0x00131393#32, 0x006383b3#32, 0x00339393#32, 0x007683b3#32, 0x0103b383#32, 0x02039e13#32, 0x030e5e13#32, 0x003e1e13#32, 0x01cf8e33#32,
  0x00e2feb3#32, 0x01de3023#32, 0x0017e2b7#32, 0x00331313#32, 0x006282b3#32, 0x0002b283#32, 0xfbdff06f#32, 0x00008067#32]
def CODE_ms_twins : List (BitVec 32) := [
  0x06113c23#32, 0xde5ff0ef#32, 0x07813083#32, 0x00000893#32, 0x0013a537#32, 0x0015c5b7#32, 0x003c9613#32, 0x10060c63#32, 0x00050293#32, 0x00c50333#32,
  0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32, 0x00800713#32, 0x08c77e63#32, 0x00000293#32, 0x00e287b3#32, 0x00c7e463#32, 0x00060793#32,
  0x00e78833#32, 0x00c86463#32, 0x00060813#32, 0x00550333#32, 0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32,
  0x00033e83#32, 0x0003bf03#32, 0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32, 0x008eb883#32, 0x008f3f83#32,
  0x011fe863#32, 0x01de3023#32, 0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xfade6ee3#32, 0xf8c2e2e3#32, 0x00050293#32,
  0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32, 0x00000893#32, 0x00c50633#32, 0xff860613#32, 0x00100f93#32, 0x030f9f93#32, 0x04c57463#32,
  0x00053e83#32, 0x00853f03#32, 0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32, 0x008eb283#32, 0x008f3303#32, 0xfc629ee3#32, 0x00100893#32,
  0x010eb283#32, 0x01f2e2b3#32, 0x005eb823#32, 0x010f3283#32, 0x01f2e2b3#32, 0x005f3823#32, 0xfbdff06f#32, 0x00008067#32]
def CODE_ms_pair : List (BitVec 32) := [
  0x010c3503#32, 0x018c3583#32, 0xfff58593#32, 0x008c3283#32, 0x0012f293#32, 0x00029863#32, 0x00050313#32, 0x00058513#32, 0x00030593#32, 0x00008067#32]
def CODE_ms_next_pair : List (BitVec 32) := [
  0x08113423#32, 0x01059313#32, 0x00656333#32, 0x08613023#32, 0xc8dff0ef#32, 0x008c3283#32, 0x0012f293#32, 0x00058313#32, 0x00029463#32, 0x00050313#32,
  0x01033303#32, 0x01031313#32, 0x03035313#32, 0x006c3c23#32, 0xca1ff0ef#32, 0x08013603#32, 0x08813083#32, 0x00008067#32]
def CODE_ms_read : List (BitVec 32) := [
  0x08113423#32, 0x06a13823#32, 0xc39ff0ef#32, 0x00000f93#32, 0x01447463#32, 0x0184bf83#32, 0x02000713#32, 0x0204b783#32, 0xd45ff0ef#32, 0x00144293#32,
  0x0284b303#32, 0x006292b3#32, 0x00f282b3#32, 0x01e282b3#32, 0x0002b283#32, 0x02029293#32, 0x0202d293#32, 0x07013383#32, 0x00145413#32, 0xfc048493#32,
  0x00541313#32, 0x006b0c33#32, 0x008c3303#32, 0x00130313#32, 0x006c3423#32, 0x007c3823#32, 0x005c3c23#32, 0x000c3c83#32, 0x08813083#32, 0x00008067#32]
abbrev CODE_rep_nodem : List (BitVec 32) := S2795.Machine.Img.CODE_rep_nodem
abbrev CODE_mulmod : List (BitVec 32) := S2795.Machine.Img.CODE_mulmod
abbrev CODE_coefs : List (BitVec 32) := S2795.Machine.Img.CODE_coefs
abbrev CODE_poly_at : List (BitVec 32) := S2795.Machine.Img.CODE_poly_at
def CODE_ht_leaf : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05813423#32,
  0x07b13023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00080b13#32, 0x00000c13#32, 0x000012b7#32,
  0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00397513#32, 0x01600293#32, 0x02550533#32,
  0x01b50533#32, 0x00150513#32, 0x000b0593#32, 0xf29ff0ef#32, 0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098463#32,
  0x06d13423#32, 0x000012b7#32, 0x26028293#32, 0x003d9313#32, 0x006282b3#32, 0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32,
  0x00000793#32, 0x00000893#32, 0x25c000ef#32, 0x005d9313#32, 0x006982b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x06813683#32, 0x00048713#32,
  0x07813783#32, 0x07013803#32, 0x00000893#32, 0x230000ef#32, 0x0180006f#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00000893#32, 0x218000ef#32,
  0x004d9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34de8e3#32,
  0x000a0513#32, 0x1cc000ef#32, 0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32,
  0x00953423#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0xa9dff0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04813c03#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32]
def CODE_ht_tree : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x07013023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32,
  0x003b7293#32, 0x02029863#32, 0x002b5613#32, 0x0029d293#32, 0x00004bb7#32, 0x300b8b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32,
  0x008ab683#32, 0x000b8713#32, 0xc1dff0ef#32, 0x013b1e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0300006f#32,
  0x00000693#32, 0x014b1463#32, 0x070ab683#32, 0x00040513#32, 0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32,
  0xd85ff0ef#32, 0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32, 0xd51ff0ef#32, 0x000ab283#32, 0x40b282b3#32, 0x00100313#32,
  0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32, 0x001b0b13#32, 0x008ab283#32, 0xf25b6ee3#32,
  0x06013503#32, 0x00090593#32, 0x00048613#32, 0xf19fe0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32, 0x00008067#32]

/-- `CODE_ht_tree` with the keygen offsets of its calls (`leaf_pos` sits in the rest of the `hout_node_c1` slot; no `kg_rest2`). -/
def CODE_KG_ht_tree : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x07013023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32,
  0x003b7293#32, 0x02029863#32, 0x002b5613#32, 0x0029d293#32, 0x00004bb7#32, 0x300b8b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32,
  0x008ab683#32, 0x000b8713#32, 0xc39ff0ef#32, 0x013b1e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0300006f#32,
  0x00000693#32, 0x014b1463#32, 0x070ab683#32, 0x00040513#32, 0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32,
  0xd85ff0ef#32, 0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32, 0x96dff0ef#32, 0x000ab283#32, 0x40b282b3#32, 0x00100313#32,
  0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32, 0x001b0b13#32, 0x008ab283#32, 0xf25b6ee3#32,
  0x06013503#32, 0x00090593#32, 0x00048613#32, 0xf39fe0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32, 0x00008067#32]
def CODE_KG_fold_go : List (BitVec 32) := [
  0xfd8ff06f#32]
/-- The table decoder of keygen, first part: the four instructions that set it up, and a jump to the rest. It sits at the start of
`hout_node_c1`, a block that keygen never reaches. -/
def CODE_rodec_kg_pre : List (BitVec 32) := [
  0x10010e13#32, 0xd00e0313#32, 0xffceef37#32, 0x001f0f13#32, 0x1580006f#32]
/-- What is left of the unreached block `hout_node_c1`: it keeps the addresses of the blocks after it. -/
def CODE_kg_rest1 : List (BitVec 32) := CODE_hout_node_c1.drop 5
/-- The table decoder of keygen: the loop, and the instruction that sets `sp`. With `CODE_rodec_kg_tail` it sits at the start of
`rep_nodem`, a block that keygen never reaches. -/
def CODE_rodec_kg : List (BitVec 32) := [
  0x00000393#32, 0x00010e83#32, 0x00110113#32, 0x00739393#32, 0x01d383b3#32, 0xfe0ed8e3#32, 0x03f38293#32, 0x01d2ee63#32, 0x00329293#32, 0x00828f93#32,
  0x006282b3#32, 0x0002b283#32, 0x000f9463#32, 0x01e282b3#32, 0x00533023#32, 0x00830313#32, 0xfdc360e3#32, 0xd0030113#32]
/-- `mv a5, sp`, the first instruction of the program, and the way back to the second. -/
def CODE_rodec_kg_tail : List (BitVec 32) := [
  0x00010793#32, 0xb9cff06f#32]
/-- What is left of the unreached block `rep_nodem`. -/
def CODE_kg_rest2 : List (BitVec 32) := CODE_rep_nodem.drop 20
def keygenCode : List (BitVec 32) :=
  CODE_kg_start ++ CODE_ms_far ++ CODE_ms_go ++ CODE_ms_search ++ CODE_ms_base ++ CODE_ms_kids ++ CODE_ms_hjoin ++ CODE_ms_htip ++ CODE_ms_append ++ CODE_ms_link ++ CODE_ms_mark ++ CODE_ms_twins ++ CODE_ms_pair ++ CODE_ms_next_pair ++ CODE_ms_read ++ CODE_rodec_kg_pre ++ CODE_leaf_pos ++ CODE_hout_nodem ++ CODE_hash_merge_m ++ CODE_run_chain ++ CODE_rodec_kg ++ CODE_rodec_kg_tail ++ CODE_mulmod ++ CODE_coefs ++ CODE_poly_at ++ CODE_ht_leaf ++ CODE_KG_ht_tree ++ CODE_fold_buf ++ CODE_run_fold ++ CODE_KG_fold_go

/-- The table of keygen as 64-bit words: the metadata row of layer 3 (16 words), then the search table of the top tree (80 words). The image
carries it packed (`kgData`), and the decoder at the start of the program writes it at `0xfffd00`. -/
def kroWords : List (BitVec 64) := [
  0x9#64, 0x1a0#64, 0x1c#64, 0x16#64, 0x2b#64, 0x190#64, 0xd758#64, 0x140ced#64,
  0x189c544f8#64, 0xda2f03ae92707644#64, 0xa66dfdad0293#64, 0xc4e35371bb611068#64, 0x10000#64, 0x140#64, 0x2de0#64, 0x0#64,
  0xd0#64, 0xe#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0xe7a60#64, 0x542d0#64, 0x1c0f#64, 0x7ffff#64, 0xffffffffffd6e000#64, 0x16#64, 0x6ffe3200#64, 0xffffffffffd6e000#64,
  0x1fb9a0#64, 0xf300#64, 0x510#64, 0x7f#64, 0xd6d000#64, 0xa#64, 0x5ffc3200#64, 0xd6e000#64,
  0x246e20#64, 0x5c70#64, 0x1ed#64, 0x3f#64, 0xd6f000#64, 0x9#64, 0x4ff83200#64, 0xd70000#64,
  0x26f920#64, 0x33c0#64, 0x114#64, 0x1f#64, 0xd71000#64, 0x8#64, 0x3ff03200#64, 0xd72000#64,
  0x290920#64, 0x2340#64, 0xbc#64, 0xf#64, 0xd73000#64, 0x7#64, 0x2fe03200#64, 0xd74000#64,
  0x2b1920#64, 0x1b00#64, 0x90#64, 0x7#64, 0xd75000#64, 0x6#64, 0x1fc03200#64, 0xd76000#64,
  0x296920#64, 0x1e60#64, 0xa2#64, 0xf#64, 0xd74000#64, 0x7#64, 0xf803200#64, 0xd78000#64,
  0x467920#64, 0x150#64, 0xe#64, 0x0#64, 0xd7f800#64, 0x3#64, 0xffffffffff003200#64, 0xd80000#64,
  0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]

/-- The data of the image: the stream of the 96 table words. -/
def kgData : List Byte := [
  202#8, 3#8, 225#8, 221#8, 215#8, 236#8, 3#8, 209#8, 3#8, 47#8, 153#8, 80#8, 26#8, 174#8, 24#8, 78#8, 21#8, 10#8, 185#8, 1#8, 90#8, 23#8, 64#8, 117#8, 105#8, 19#8, 65#8, 109#8, 133#8, 41#8, 77#8, 95#8,
  109#8, 52#8, 5#8, 212#8, 1#8, 68#8, 113#8, 84#8, 110#8, 27#8, 91#8, 4#8, 33#8, 169#8, 4#8, 0#8, 193#8, 3#8, 129#8, 92#8, 161#8, 193#8, 2#8, 145#8, 207#8, 193#8, 193#8, 193#8, 193#8, 193#8, 193#8, 57#8,
  117#8, 161#8, 21#8, 6#8, 145#8, 56#8, 208#8, 32#8, 0#8, 192#8, 192#8, 215#8, 6#8, 127#8, 120#8, 100#8, 193#8, 190#8, 126#8, 115#8, 225#8, 3#8, 102#8, 193#8, 10#8, 209#8, 1#8, 192#8, 6#8, 91#8, 32#8, 193#8,
  203#8, 5#8, 127#8, 112#8, 100#8, 193#8, 6#8, 91#8, 64#8, 193#8, 1#8, 17#8, 92#8, 225#8, 1#8, 57#8, 177#8, 4#8, 174#8, 1#8, 128#8, 6#8, 91#8, 96#8, 193#8, 202#8, 4#8, 127#8, 96#8, 100#8, 193#8, 6#8,
  92#8, 0#8, 193#8, 1#8, 27#8, 114#8, 225#8, 104#8, 129#8, 2#8, 213#8, 224#8, 6#8, 92#8, 32#8, 193#8, 201#8, 3#8, 127#8, 64#8, 100#8, 193#8, 6#8, 92#8, 64#8, 193#8, 1#8, 36#8, 18#8, 225#8, 71#8, 129#8,
  1#8, 253#8, 208#8, 6#8, 92#8, 96#8, 193#8, 200#8, 2#8, 127#8, 0#8, 100#8, 193#8, 6#8, 93#8, 0#8, 193#8, 1#8, 44#8, 50#8, 225#8, 54#8, 193#8, 1#8, 209#8, 200#8, 6#8, 93#8, 32#8, 193#8, 199#8, 1#8,
  126#8, 0#8, 100#8, 193#8, 6#8, 93#8, 64#8, 193#8, 1#8, 37#8, 82#8, 225#8, 61#8, 161#8, 1#8, 227#8, 208#8, 180#8, 200#8, 124#8, 0#8, 100#8, 193#8, 6#8, 94#8, 0#8, 193#8, 2#8, 25#8, 114#8, 225#8, 3#8,
  145#8, 207#8, 193#8, 6#8, 95#8, 112#8, 193#8, 196#8, 1#8, 127#8, 127#8, 127#8, 127#8, 127#8, 120#8, 0#8, 100#8, 193#8, 6#8, 96#8, 0#8, 193#8, 193#8, 193#8, 193#8, 193#8, 193#8, 193#8, 193#8, 193#8]

def keygenImage : Image := ⟨keygenCode, kgData⟩
theorem keygen_byteSize : keygenImage.byteSize = 5266 := by decide +kernel
/-- Start of the data of the image: the stream. -/
abbrev KG_DB : Nat := 0xffff00
theorem dataBase_keygen : dataBase keygenImage = KG_DB := by decide +kernel

/-! ### Memory of the search, the same in keygen and sign -/
/-- 32 bytes per heap node. -/
abbrev MS_STATE : Nat := 0x110000
/-- End of the first clearing loop: states, `MS_HL` and `MS_MARK`. -/
abbrev MS_STATE_END : Nat := 0x128000
/-- First known pair of a left entry, 8 bytes each. -/
abbrev MS_HL : Nat := 0x118000
/-- Known pair of a right entry, 8 bytes each. -/
abbrev MS_MARK : Nat := 0x120000
/-- Entries taken by a node, in order, 8 bytes each. -/
abbrev MS_ES : Nat := 0x128000
/-- Merge sort, first array of pointers. -/
abbrev MS_SA : Nat := 0x13a000
/-- Merge sort, second array. -/
abbrev MS_SB : Nat := 0x15c000
/-- Next known pair of the same left entry, 8 bytes each. -/
abbrev MS_HN : Nat := 0x17e000
/-- Entries, 24 bytes each; places in the table. -/
abbrev MS_ENT : Nat := 0x190000
/-- Buckets, 8 bytes each; places in the table. -/
abbrev MS_TAB : Nat := 0x56e000
/-- End of the buckets. -/
abbrev MS_TAB_END : Nat := 0xd96000

/-! ### Labels inside routines (instruction index) -/
abbrev LB_kg_root : Nat := 16
abbrev LB_far_stop : Nat := 1
abbrev LB_far_clean : Nat := 2
abbrev LB_far_root : Nat := 3
abbrev LB_g_start : Nat := 4
abbrev LB_g_pick : Nat := 8
abbrev LB_g_root : Nat := 12
abbrev LB_ms_zstate : Nat := 24
abbrev LB_ms_ztab : Nat := 29
abbrev LB_m1_ask : Nat := 42
abbrev LB_m1_look : Nat := 48
abbrev LB_m1_pair : Nat := 56
abbrev LB_m1_tip : Nat := 61
abbrev LB_m1_put : Nat := 63
abbrev LB_m1_found : Nat := 67
abbrev LB_m1_store : Nat := 68
abbrev LB_m1_check : Nat := 69
abbrev LB_m1_level : Nat := 71
abbrev LB_m1_row : Nat := 74
abbrev LB_ms_pick : Nat := 82
abbrev LB_ms_pick1 : Nat := 83
abbrev LB_ms_node : Nat := 85
abbrev LB_ms_row : Nat := 88
abbrev LB_ms_next : Nat := 111
abbrev LB_m2_start : Nat := 116
abbrev LB_m2_start1 : Nat := 117
abbrev LB_m2_down : Nat := 118
abbrev LB_m2_tip : Nat := 122
abbrev LB_m2_nonce : Nat := 125
abbrev LB_m2_all : Nat := 129
abbrev LB_m2_fill : Nat := 132
abbrev LB_m2_join : Nat := 137
abbrev LB_m2_more : Nat := 140
abbrev LB_m2_side : Nat := 155
abbrev LB_m2_read : Nat := 159
abbrev LB_m2_pair : Nat := 164
abbrev LB_m2_full : Nat := 168
abbrev LB_m2_zhl : Nat := 175
abbrev LB_m2_hl : Nat := 188
abbrev LB_m2_go : Nat := 200
abbrev LB_m2_x : Nat := 209
abbrev LB_m2_bucket : Nat := 219
abbrev LB_m2_y : Nat := 232
abbrev LB_m2_known : Nat := 255
abbrev LB_m2_xend : Nat := 261
abbrev LB_m2_lists : Nat := 271
abbrev LB_m2_clear : Nat := 272
abbrev LB_m2_mask : Nat := 278
abbrev LB_m2_zt : Nat := 284
abbrev LB_m2_use : Nat := 292
abbrev LB_m2_next : Nat := 304
abbrev LB_m2_root1 : Nat := 313
abbrev LB_m2_root : Nat := 320
abbrev LB_ms_ret : Nat := 346
abbrev LB_mh_owner : Nat := 17
abbrev LB_mh_go : Nat := 20
abbrev LB_ml_tail : Nat := 18
abbrev LB_mm_loop : Nat := 9
abbrev LB_mm_done : Nat := 27
abbrev LB_so_fill : Nat := 10
abbrev LB_so_pass : Nat := 15
abbrev LB_so_run : Nat := 17
abbrev LB_so_mid : Nat := 20
abbrev LB_so_end : Nat := 23
abbrev LB_so_step : Nat := 30
abbrev LB_so_left : Nat := 41
abbrev LB_so_right : Nat := 44
abbrev LB_so_put : Nat := 46
abbrev LB_so_sorted : Nat := 54
abbrev LB_so_twin : Nat := 59
abbrev LB_so_ret : Nat := 77
abbrev LB_mp_ret : Nat := 9
abbrev LB_mn_adv : Nat := 10
abbrev LB_mr_mask : Nat := 6
abbrev LB_cf_n : Nat := 14
abbrev LB_cf_prf : Nat := 39
abbrev LB_cf_dig : Nat := 46
abbrev LB_cf_limb : Nat := 54
abbrev LB_pa_loop : Nat := 10
abbrev LB_htl_zbuf : Nat := 23
abbrev LB_htl_chain_loop : Nat := 27
abbrev LB_htl_full : Nat := 65
abbrev LB_htl_end : Nat := 70
abbrev LB_tr_leaf : Nat := 20
abbrev LB_tr_have : Nat := 33
abbrev LB_tr_comp : Nat := 40
abbrev LB_tr_call : Nat := 43
abbrev LB_tr_store : Nat := 51

abbrev KG_PC_kg_start : BitVec 64 := 0x1000#64
theorem codeAt_KG_kg_start : CodeAt keygenImage KG_PC_kg_start CODE_kg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 0).take 34 = CODE_kg_start := by decide +kernel
  exact h ▸ List.take_prefix 34 (keygenImage.code.drop 0)
abbrev KG_PC_ms_far : BitVec 64 := 0x1088#64
theorem codeAt_KG_ms_far : CodeAt keygenImage KG_PC_ms_far CODE_ms_far := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 34).take 4 = CODE_ms_far := by decide +kernel
  exact h ▸ List.take_prefix 4 (keygenImage.code.drop 34)
abbrev KG_PC_ms_go : BitVec 64 := 0x1098#64
theorem codeAt_KG_ms_go : CodeAt keygenImage KG_PC_ms_go CODE_ms_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 38).take 16 = CODE_ms_go := by decide +kernel
  exact h ▸ List.take_prefix 16 (keygenImage.code.drop 38)
abbrev KG_PC_ms_search : BitVec 64 := 0x10d8#64
theorem codeAt_KG_ms_search : CodeAt keygenImage KG_PC_ms_search CODE_ms_search := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 54).take 361 = CODE_ms_search := by decide +kernel
  exact h ▸ List.take_prefix 361 (keygenImage.code.drop 54)
abbrev KG_PC_ms_base : BitVec 64 := 0x167c#64
theorem codeAt_KG_ms_base : CodeAt keygenImage KG_PC_ms_base CODE_ms_base := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 415).take 5 = CODE_ms_base := by decide +kernel
  exact h ▸ List.take_prefix 5 (keygenImage.code.drop 415)
abbrev KG_PC_ms_kids : BitVec 64 := 0x1690#64
theorem codeAt_KG_ms_kids : CodeAt keygenImage KG_PC_ms_kids CODE_ms_kids := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 420).take 15 = CODE_ms_kids := by decide +kernel
  exact h ▸ List.take_prefix 15 (keygenImage.code.drop 420)
abbrev KG_PC_ms_hjoin : BitVec 64 := 0x16cc#64
theorem codeAt_KG_ms_hjoin : CodeAt keygenImage KG_PC_ms_hjoin CODE_ms_hjoin := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 435).take 15 = CODE_ms_hjoin := by decide +kernel
  exact h ▸ List.take_prefix 15 (keygenImage.code.drop 435)
abbrev KG_PC_ms_htip : BitVec 64 := 0x1708#64
theorem codeAt_KG_ms_htip : CodeAt keygenImage KG_PC_ms_htip CODE_ms_htip := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 450).take 24 = CODE_ms_htip := by decide +kernel
  exact h ▸ List.take_prefix 24 (keygenImage.code.drop 450)
abbrev KG_PC_ms_append : BitVec 64 := 0x1768#64
theorem codeAt_KG_ms_append : CodeAt keygenImage KG_PC_ms_append CODE_ms_append := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 474).take 14 = CODE_ms_append := by decide +kernel
  exact h ▸ List.take_prefix 14 (keygenImage.code.drop 474)
abbrev KG_PC_ms_link : BitVec 64 := 0x17a0#64
theorem codeAt_KG_ms_link : CodeAt keygenImage KG_PC_ms_link CODE_ms_link := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 488).take 33 = CODE_ms_link := by decide +kernel
  exact h ▸ List.take_prefix 33 (keygenImage.code.drop 488)
abbrev KG_PC_ms_mark : BitVec 64 := 0x1824#64
theorem codeAt_KG_ms_mark : CodeAt keygenImage KG_PC_ms_mark CODE_ms_mark := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 521).take 28 = CODE_ms_mark := by decide +kernel
  exact h ▸ List.take_prefix 28 (keygenImage.code.drop 521)
abbrev KG_PC_ms_twins : BitVec 64 := 0x1894#64
theorem codeAt_KG_ms_twins : CodeAt keygenImage KG_PC_ms_twins CODE_ms_twins := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 549).take 78 = CODE_ms_twins := by decide +kernel
  exact h ▸ List.take_prefix 78 (keygenImage.code.drop 549)
abbrev KG_PC_ms_pair : BitVec 64 := 0x19cc#64
theorem codeAt_KG_ms_pair : CodeAt keygenImage KG_PC_ms_pair CODE_ms_pair := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 627).take 10 = CODE_ms_pair := by decide +kernel
  exact h ▸ List.take_prefix 10 (keygenImage.code.drop 627)
abbrev KG_PC_ms_next_pair : BitVec 64 := 0x19f4#64
theorem codeAt_KG_ms_next_pair : CodeAt keygenImage KG_PC_ms_next_pair CODE_ms_next_pair := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 637).take 18 = CODE_ms_next_pair := by decide +kernel
  exact h ▸ List.take_prefix 18 (keygenImage.code.drop 637)
abbrev KG_PC_ms_read : BitVec 64 := 0x1a3c#64
theorem codeAt_KG_ms_read : CodeAt keygenImage KG_PC_ms_read CODE_ms_read := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 655).take 30 = CODE_ms_read := by decide +kernel
  exact h ▸ List.take_prefix 30 (keygenImage.code.drop 655)
abbrev KG_PC_rodec_pre : BitVec 64 := 0x1ab4#64
theorem codeAt_KG_rodec_pre : CodeAt keygenImage KG_PC_rodec_pre CODE_rodec_kg_pre := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 685).take 5 = CODE_rodec_kg_pre := by decide +kernel
  exact h ▸ List.take_prefix 5 (keygenImage.code.drop 685)
abbrev KG_PC_hout_nodem : BitVec 64 := 0x1ae4#64
theorem codeAt_KG_hout_nodem : CodeAt keygenImage KG_PC_hout_nodem CODE_hout_nodem := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 697).take 13 = CODE_hout_nodem := by decide +kernel
  exact h ▸ List.take_prefix 13 (keygenImage.code.drop 697)
abbrev KG_PC_hash_merge_m : BitVec 64 := 0x1b18#64
theorem codeAt_KG_hash_merge_m : CodeAt keygenImage KG_PC_hash_merge_m CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 710).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (keygenImage.code.drop 710)
abbrev KG_PC_run_chain : BitVec 64 := 0x1b68#64
theorem codeAt_KG_run_chain : CodeAt keygenImage KG_PC_run_chain CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 730).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (keygenImage.code.drop 730)
abbrev KG_PC_rodec : BitVec 64 := 0x1c1c#64
theorem codeAt_KG_rodec : CodeAt keygenImage KG_PC_rodec CODE_rodec_kg := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 775).take 18 = CODE_rodec_kg := by decide +kernel
  exact h ▸ List.take_prefix 18 (keygenImage.code.drop 775)
abbrev KG_PC_rodec_tail : BitVec 64 := 0x1c64#64
theorem codeAt_KG_rodec_tail : CodeAt keygenImage KG_PC_rodec_tail CODE_rodec_kg_tail := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 793).take 2 = CODE_rodec_kg_tail := by decide +kernel
  exact h ▸ List.take_prefix 2 (keygenImage.code.drop 793)
abbrev KG_PC_mulmod : BitVec 64 := 0x1c6c#64
theorem codeAt_KG_mulmod : CodeAt keygenImage KG_PC_mulmod CODE_mulmod := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 795).take 50 = CODE_mulmod := by decide +kernel
  exact h ▸ List.take_prefix 50 (keygenImage.code.drop 795)
abbrev KG_PC_coefs : BitVec 64 := 0x1d34#64
theorem codeAt_KG_coefs : CodeAt keygenImage KG_PC_coefs CODE_coefs := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 845).take 80 = CODE_coefs := by decide +kernel
  exact h ▸ List.take_prefix 80 (keygenImage.code.drop 845)
abbrev KG_PC_poly_at : BitVec 64 := 0x1e74#64
theorem codeAt_KG_poly_at : CodeAt keygenImage KG_PC_poly_at CODE_poly_at := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 925).take 21 = CODE_poly_at := by decide +kernel
  exact h ▸ List.take_prefix 21 (keygenImage.code.drop 925)
abbrev KG_PC_leaf_pos : BitVec 64 := 0x1ac8#64
theorem codeAt_KG_leaf_pos : CodeAt keygenImage KG_PC_leaf_pos CODE_leaf_pos := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 690).take 7 = CODE_leaf_pos := by decide +kernel
  exact h ▸ List.take_prefix 7 (keygenImage.code.drop 690)
abbrev KG_PC_ht_leaf : BitVec 64 := 0x1ec8#64
theorem codeAt_KG_ht_leaf : CodeAt keygenImage KG_PC_ht_leaf CODE_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 946).take 109 = CODE_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 109 (keygenImage.code.drop 946)
abbrev KG_PC_ht_tree : BitVec 64 := 0x207c#64
theorem codeAt_KG_ht_tree : CodeAt keygenImage KG_PC_ht_tree CODE_KG_ht_tree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1055).take 87 = CODE_KG_ht_tree := by decide +kernel
  exact h ▸ List.take_prefix 87 (keygenImage.code.drop 1055)
abbrev KG_PC_fold_buf : BitVec 64 := 0x21d8#64
theorem codeAt_KG_fold_buf : CodeAt keygenImage KG_PC_fold_buf CODE_fold_buf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1142).take 7 = CODE_fold_buf := by decide +kernel
  exact h ▸ List.take_prefix 7 (keygenImage.code.drop 1142)
abbrev KG_PC_run_fold : BitVec 64 := 0x21f4#64
theorem codeAt_KG_run_fold : CodeAt keygenImage KG_PC_run_fold CODE_run_fold := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1149).take 103 = CODE_run_fold := by decide +kernel
  exact h ▸ List.take_prefix 103 (keygenImage.code.drop 1149)
abbrev KG_PC_fold_go : BitVec 64 := 0x2390#64
theorem codeAt_KG_fold_go : CodeAt keygenImage KG_PC_fold_go CODE_KG_fold_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1252).take 1 = CODE_KG_fold_go := by decide +kernel
  exact h ▸ List.take_prefix 1 (keygenImage.code.drop 1252)

end ShrincsGolfCandidate.S2769.Machine
