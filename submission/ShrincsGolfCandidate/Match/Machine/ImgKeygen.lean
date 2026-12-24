-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.Img
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv
def CODE_kg_start : List (BitVec 32) := [
  0x00010793#32, 0x00300513#32, 0x00000593#32, 0x00050637#32, 0xfff00693#32, 0xfff00713#32, 0x08010813#32, 0x080010ef#32, 0x000502b7#32, 0x00051e63#32,
  0x0402b023#32, 0x0402b423#32, 0x0402b823#32, 0x0602b023#32, 0x0602b423#32, 0x0602b823#32, 0x0402b603#32, 0x0482b683#32, 0x0502b703#32, 0x0602b783#32,
  0x0682b803#32, 0x0702b883#32, 0x40002537#32, 0x90050513#32, 0x00151513#32, 0x00000593#32, 0x2b1000ef#32, 0x3780106f#32, 0x02503023#32, 0x00863283#32,
  0x02503423#32, 0x00100293#32, 0x00000513#32, 0x00000073#32]
def CODE_kg_patch_tail : List (BitVec 32) := [0x03816383#32, 0x0e712a23#32, 0x0e713c23#32, 0x3890006f#32]
def CODE_ms_go : List (BitVec 32) := [
  0x0184b283#32, 0xfe0296e3#32, 0x04a9bc23#32, 0x1440006f#32, 0x06813483#32, 0x0184b283#32, 0xfc029ee3#32, 0x1f80006f#32, 0x06813483#32, 0x0184b283#32,
  0xfc0298e3#32, 0x1600006f#32, 0x0184b283#32, 0xfc0294e3#32, 0x0684b303#32, 0x4e80006f#32]
def CODE_ms_search : List (BitVec 32) := [
  0xf7010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x06a13423#32, 0x00050493#32, 0x00058993#32, 0x00060913#32, 0x00053a03#32, 0x00853a83#32,
  0x01053b83#32, 0x00110b37#32, 0x000b0293#32, 0x00130337#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x005b82b7#32, 0x5f8000ef#32, 0x0002b023#32,
  0x0002b423#32, 0x0002b823#32, 0x0002bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32, 0x04028293#32, 0xfc62eee3#32, 0x00100413#32,
  0x020b0c13#32, 0x01c0006f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32, 0x05447063#32, 0x5b4000ef#32, 0x106cfa63#32, 0x018c3383#32, 0x00039e63#32,
  0x008c3283#32, 0x0012f293#32, 0x00141413#32, 0x00540433#32, 0x04048493#32, 0xfcdff06f#32, 0x015000ef#32, 0x00100313#32, 0x02640263#32, 0x031000ef#32,
  0x00c0006f#32, 0x0d5cfe63#32, 0x538000ef#32, 0x594000ef#32, 0xfffc8513#32, 0x061000ef#32, 0xfb9ff06f#32, 0xeb5ff06f#32, 0x06b9bc23#32, 0x00200413#32,
  0x00200d93#32, 0x01b41663#32, 0x001d9d93#32, 0x04048493#32, 0x00541293#32, 0x005b02b3#32, 0x0002bc83#32, 0x688000ef#32, 0x08089c63#32, 0x00140413#32,
  0x001a1293#32, 0xfc546ce3#32, 0xe99ff06f#32, 0x00200413#32, 0x00200d93#32, 0x01b41663#32, 0x001d9d93#32, 0x04048493#32, 0x444000ef#32, 0x00541293#32,
  0x00598fb3#32, 0x018fb383#32, 0x00139e13#32, 0x007e0e33#32, 0x003e1e13#32, 0x01c68e33#32, 0x000e3703#32, 0x008e3783#32, 0x010e3803#32, 0x00efb023#32,
  0x00ffb423#32, 0x000fb823#32, 0x03447263#32, 0x00641293#32, 0x005982b3#32, 0x03081313#32, 0x03035313#32, 0x0062bc23#32, 0x02081313#32, 0x03035313#32,
  0x0262bc23#32, 0x00140413#32, 0x001a1293#32, 0xf85468e3#32, 0x00100513#32, 0x39c0006f#32, 0xe01ff06f#32, 0x00100413#32, 0x01447863#32, 0x00141413#32,
  0x04048493#32, 0xff5ff06f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32, 0x015cf863#32, 0x438000ef#32, 0x494000ef#32, 0xff5ff06f#32, 0x019c3423#32,
  0x001302b7#32, 0x00000d13#32, 0x01a2b023#32, 0x00828293#32, 0x001d0d13#32, 0xff9d6ae3#32, 0x21c0006f#32, 0x00541293#32, 0x005b0c33#32, 0x000c3c83#32,
  0x440000ef#32, 0x065cf663#32, 0x018c3383#32, 0x04039a63#32, 0x008c3283#32, 0x00641313#32, 0x006b0333#32, 0x00833383#32, 0x02833e03#32, 0x01c38eb3#32,
  0x05d2f463#32, 0x0012d513#32, 0x0012f313#32, 0x00030463#32, 0x000e0393#32, 0x00756863#32, 0x00128293#32, 0x005c3423#32, 0xfb9ff06f#32, 0x00141413#32,
  0x00640433#32, 0x04048493#32, 0x6dc000ef#32, 0xfa5ff06f#32, 0x664000ef#32, 0x688000ef#32, 0x3f8000ef#32, 0xf95ff06f#32, 0x019c3423#32, 0x00641293#32,
  0x005b02b3#32, 0x0002b283#32, 0x00118337#32, 0x00329293#32, 0x005302b3#32, 0x00033023#32, 0x00830313#32, 0xfe536ce3#32, 0x2dc000ef#32, 0x000c8293#32,
  0x001c9313#32, 0x01930333#32, 0x00331313#32, 0x00668333#32, 0x00118fb7#32, 0x00172f37#32, 0x003c9393#32, 0x007f0f33#32, 0x02028863#32, 0xfe830313#32,
  0xff8f0f13#32, 0x01033383#32, 0x03039e13#32, 0x02de5e13#32, 0x01cf8e33#32, 0x000e3e83#32, 0x01df3023#32, 0x005e3023#32, 0xfff28293#32, 0xfd5ff06f#32,
  0x00000d13#32, 0x0684b303#32, 0x00141e13#32, 0x006e12b3#32, 0x35c000ef#32, 0x006282b3#32, 0x0002bd83#32, 0x020d9d93#32, 0x020ddd93#32, 0x0e0d8c63#32,
  0x00100713#32, 0x400000ef#32, 0xfffd8513#32, 0x00000593#32, 0x260000ef#32, 0x00000f93#32, 0x00141293#32, 0x0142f463#32, 0x310000ef#32, 0x00053f03#32,
  0x01ff7f33#32, 0x003f1f13#32, 0x0012ee13#32, 0x0684b303#32, 0x006e12b3#32, 0x308000ef#32, 0x006282b3#32, 0x01e282b3#32, 0x0002b283#32, 0x02029293#32,
  0x0202d293#32, 0x06513823#32, 0x07013383#32, 0x06038863#32, 0x2c8000ef#32, 0x065d0463#32, 0xfffd8513#32, 0xfff38593#32, 0x01059313#32, 0x00656333#32,
  0x08613023#32, 0x00359293#32, 0x00124337#32, 0x005302b3#32, 0x0002b283#32, 0x1e4000ef#32, 0x0105b303#32, 0x03035313#32, 0x06613823#32, 0xfff28313#32,
  0x00029a63#32, 0x208000ef#32, 0x08013603#32, 0x29c000ef#32, 0xfffc8313#32, 0x001302b7#32, 0x003d1393#32, 0x007282b3#32, 0x0062b023#32, 0x001d0d13#32,
  0xf91ff06f#32, 0x00000713#32, 0x334000ef#32, 0x254000ef#32, 0x005d0e63#32, 0xfffd8513#32, 0x00000593#32, 0x18c000ef#32, 0x01053d83#32, 0x030ddd93#32,
  0xf0dff06f#32, 0x380000ef#32, 0x164000ef#32, 0x00000f93#32, 0x01447463#32, 0x228000ef#32, 0x00147293#32, 0x025f8fb3#32, 0x224003ef#32, 0x006412b3#32,
  0x220000ef#32, 0x006282b3#32, 0x003f9313#32, 0x00628333#32, 0x0002b023#32, 0x00828293#32, 0xfe537ce3#32, 0x03000713#32, 0x204000ef#32, 0x001305b7#32,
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
  0x020b9a63#32, 0x0304b303#32, 0x01041393#32, 0x00730333#32, 0xf0030313#32, 0x01035393#32, 0x414405b3#32, 0x0075fa63#32, 0x40b385b3#32, 0x00b383b3#32,
  0x01059593#32, 0x00b30333#32, 0x41d0006f#32, 0x7f90006f#32, 0x5f50006f#32, 0x6090006f#32, 0x6450006f#32, 0x6810006f#32, 0x6bd0006f#32, 0x6f90006f#32,
  0x7190006f#32, 0x7450006f#32, 0x7710006f#32, 0x79d0006f#32]
def CODE_ms_append : List (BitVec 32) := [
  0x0084b283#32, 0x028282b3#32, 0x0004b303#32, 0x006286b3#32, 0x001c9293#32, 0x019282b3#32, 0x00329293#32, 0x005682b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x001c8c93#32, 0x019c3023#32, 0x00008067#32]
def CODE_ms_link : List (BitVec 32) := [
  0x00151293#32, 0x00a282b3#32, 0x00329293#32, 0x005682b3#32, 0x0002bf03#32, 0x01ff7f33#32, 0x003f1f13#32, 0xf99ff3ef#32, 0x00641333#32, 0x00f30333#32,
  0x01e30333#32, 0x00150513#32, 0x02051e93#32, 0x00033383#32, 0x00039863#32, 0x00aee3b3#32, 0x00733023#32, 0x00008067#32, 0x0203de13#32, 0xfffe0e13#32,
  0x001e1293#32, 0x01c282b3#32, 0x00329293#32, 0x005682b3#32, 0x00e51533#32, 0x0102be03#32, 0x00ae6e33#32, 0x01c2b823#32, 0x02039393#32, 0x0203d393#32,
  0x01d3e3b3#32, 0x00733023#32, 0x00008067#32]
def CODE_ms_mark : List (BitVec 32) := [
  0x06113c23#32, 0xe55ff0ef#32, 0x07813083#32, 0x001182b7#32, 0x003d9313#32, 0x006282b3#32, 0xff82b283#32, 0x00124fb7#32, 0x40e00733#32, 0x04028463#32,
  0xfff28313#32, 0x00131393#32, 0x006383b3#32, 0x00339393#32, 0x007683b3#32, 0x0103b383#32, 0x02039e13#32, 0x030e5e13#32, 0x003e1e13#32, 0x01cf8e33#32,
  0x00e2feb3#32, 0x01de3023#32, 0x001722b7#32, 0x00331313#32, 0x006282b3#32, 0x0002b283#32, 0xfbdff06f#32, 0x00008067#32]
def CODE_ms_twins : List (BitVec 32) := [
  0x06113c23#32, 0xde5ff0ef#32, 0x07813083#32, 0x00000893#32, 0x00146537#32, 0x0058c5b7#32, 0x003c9613#32, 0x10060c63#32, 0x00050293#32, 0x00c50333#32,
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
  0x08113423#32, 0x06a13823#32, 0xc39ff0ef#32, 0x00000f93#32, 0x01447463#32, 0xcfdff0ef#32, 0x02000713#32, 0xd09ff0ef#32, 0xd45ff0ef#32, 0x00144293#32,
  0xcf1ff3ef#32, 0x006292b3#32, 0x00f282b3#32, 0x01e282b3#32, 0x0002b283#32, 0x02029293#32, 0x0202d293#32, 0x07013383#32, 0x00145413#32, 0xfc048493#32,
  0x00541313#32, 0x006b0c33#32, 0x008c3303#32, 0x00130313#32, 0x006c3423#32, 0x007c3823#32, 0x005c3c23#32, 0x000c3c83#32, 0x08813083#32, 0x00008067#32]
abbrev CODE_rep_nodem : List (BitVec 32) := S2795.Machine.Img.CODE_rep_nodem
def CODE_mulmod : List (BitVec 32) := [
  0x02d502b3#32, 0x02d53333#32, 0x02d583b3#32, 0x02d5be33#32, 0x02d60eb3#32, 0x00e282b3#32, 0x00e2bf33#32, 0x01e30333#32, 0x00730333#32, 0x00733f33#32,
  0x00f30333#32, 0x00f33fb3#32, 0x01de0e33#32, 0x01ee0e33#32, 0x01fe0e33#32, 0x010e0e33#32, 0x007e1e13#32, 0x03935e93#32, 0x01de6e33#32, 0x08700f13#32,
  0x03ee58b3#32, 0x03ee7e33#32, 0x00188893#32, 0x00700f93#32, 0x03f88fb3#32, 0x01f282b3#32, 0x01f2bfb3#32, 0x00731313#32, 0x00735313#32, 0x01f30333#32,
  0x03935f93#32, 0x01fe0e33#32, 0x00731313#32, 0x00735313#32, 0x01ee3fb3#32, 0x41f888b3#32, 0xffff8e93#32, 0x01eefeb3#32, 0x41de0e33#32, 0x41f00fb3#32,
  0x007fff93#32, 0x039e1f13#32, 0x01e36333#32, 0x007e5613#32, 0x01f2bf33#32, 0x41f28533#32, 0x01e33fb3#32, 0x41e305b3#32, 0x41f60633#32, 0x00008067#32]
def CODE_coefs : List (BitVec 32) :=
  (((S2795.Machine.Img.CODE_coefs.set 9 0x00c00293#32).set 10 0x02560333#32).set 11 0x406686b3#32).set 17 0x32573023#32
def CODE_poly_at : List (BitVec 32) := S2795.Machine.Img.CODE_poly_at.set 4 0x3205b403#32
def CODE_ht_leaf : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05813423#32,
  0x07b13023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00080b13#32, 0x00000c13#32, 0x000012b7#32,
  0x60028293#32, 0x18028313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00c00293#32, 0x02597533#32, 0x01600293#32, 0x02550533#32,
  0x01b50533#32, 0x00150513#32, 0x000b0593#32, 0xf0dff0ef#32, 0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098463#32,
  0x06d13423#32, 0x000012b7#32, 0x26028293#32, 0x003d9313#32, 0x006282b3#32, 0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32,
  0x00000793#32, 0x00000893#32, 0x25c000ef#32, 0x005d9313#32, 0x006982b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x06813683#32, 0x00048713#32,
  0x07813783#32, 0x07013803#32, 0x00000893#32, 0x230000ef#32, 0x0180006f#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00000893#32, 0x218000ef#32,
  0x004d9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34de6e3#32,
  0x000a0513#32, 0x1cc000ef#32, 0x000705b7#32, 0x06000613#32, 0x02c90633#32, 0x00c585b3#32, 0x06058613#32, 0x01053283#32, 0x01853303#32, 0x001c7393#32,
  0x0055b023#32, 0x0065b423#32, 0x0075b823#32, 0x01050513#32, 0x02058593#32, 0x001c5c13#32, 0xfcc5eee3#32, 0x00013083#32, 0x00813403#32, 0x01013483#32,
  0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04813c03#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32]
def CODE_ht_tree : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x07013023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32,
  0x00c00313#32, 0x026b72b3#32, 0x02029663#32, 0x026b5633#32, 0x0269d2b3#32, 0x00006bb7#32, 0x00560e63#32, 0xc00b8b93#32, 0x00040513#32, 0x00048593#32,
  0x008ab683#32, 0x000b8713#32, 0xc1dff0ef#32, 0x013b1e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0300006f#32,
  0x00000693#32, 0x014b1463#32, 0x070ab683#32, 0x00040513#32, 0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32,
  0xd85ff0ef#32, 0x0400006f#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0xd51ff0ef#32, 0x000ab283#32, 0x40b282b3#32, 0x00100313#32,
  0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32, 0x001b0b13#32, 0x008ab283#32, 0xf25b6ee3#32,
  0x06013503#32, 0x00090593#32, 0x00048613#32, 0xf19fe0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32, 0x05013c83#32, 0x07010113#32, 0x00008067#32]
def CODE_KG_fold_go : List (BitVec 32) := [
  0x819ff06f#32]
def CODE_kg_rodec : List (BitVec 32) := [
  0xe0010293#32, 0x00000313#32, 0x00010383#32, 0x00110113#32, 0x00731313#32, 0x00730333#32,
  0xfe03d8e3#32, 0x08130e13#32, 0x00f3f393#32, 0x00039663#32, 0x004e5e13#32, 0x007e1e13#32,
  0x01c2b023#32, 0x00828293#32, 0xfc22e6e3#32, 0xd0028113#32, 0x00010793#32, 0xba4ff06f#32,
  0x00512423#32, 0x00612623#32, 0xc1cff06f#32
]
def CODE_kg_prefix : List (BitVec 32) := [
  0xff010113#32, 0x9b9b02b7#32, 0x38828293#32, 0x00512023#32, 0x8e03b2b7#32, 0xa9528293#32,
  0x00512223#32, 0x4e8432b7#32, 0xa0328293#32, 0x0719f337#32, 0xf4f30313#32, 0x1840006f#32
]
def CODE_KG_tip_pad : List (BitVec 32) := [
  0x00139593#32, 0x00b383b3#32, 0x00539393#32, 0x000705b7#32, 0x00b383b3#32, 0x00001537#32, 0x01253423#32, 0x0003b583#32, 0x0083b603#32, 0x0103b683#32,
  0x00b53823#32, 0x00c53c23#32, 0x0203b583#32, 0x0283b603#32, 0x0303b703#32, 0x02b53023#32, 0x02c53423#32, 0x0403b583#32, 0x0483b603#32, 0x0503b783#32,
  0x02b53823#32, 0x02c53c23#32, 0x00171713#32, 0x00279793#32, 0x00e6e6b3#32, 0x00f6e6b3#32, 0x02869693#32, 0x00d36333#32, 0x021c9593#32, 0x00b36333#32,
  0x00653023#32, 0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0xf04ff06f#32]
def CODE_ms_fix : List (BitVec 32) := [
  0xe64a0313#32, 0x00030663#32, 0x00610337#32, 0x00008067#32, 0x00dd3337#32, 0x00008067#32, 0xe64a0313#32, 0x00031c63#32, 0xf3240313#32, 0x03233313#32,
  0x00030663#32, 0x00c00313#32, 0x00008067#32, 0xc20a0313#32, 0x00031c63#32, 0xe1040313#32, 0x01033313#32, 0x00030663#32, 0x00900313#32, 0x00008067#32,
  0x0104b303#32, 0x00008067#32, 0xe64a0293#32, 0x00029c63#32, 0xf3240293#32, 0x0322b293#32, 0x00028663#32, 0x00c00293#32, 0x00008067#32, 0xc20a0293#32,
  0x00029c63#32, 0xe1040293#32, 0x0102b293#32, 0x00028663#32, 0x00900293#32, 0x00008067#32, 0x0104b283#32, 0x00008067#32, 0xe64a0f93#32, 0x000f9c63#32,
  0xf3240f93#32, 0x032fbf93#32, 0x000f8663#32, 0x00000f93#32, 0x00008067#32, 0xc20a0f93#32, 0x000f9c63#32, 0xe1040f93#32, 0x010fbf93#32, 0x000f8663#32,
  0x00000f93#32, 0x00008067#32, 0x0184bf83#32, 0x00008067#32, 0xe64a0f93#32, 0x000f9c63#32, 0xf9940f93#32, 0x019fbf93#32, 0x000f8663#32, 0x00000f93#32,
  0x00008067#32, 0xc20a0f93#32, 0x000f9c63#32, 0xf0840f93#32, 0x008fbf93#32, 0x000f8663#32, 0x00000f93#32, 0x00008067#32, 0x0584bf83#32, 0x00008067#32,
  0xe64a0313#32, 0x00031c63#32, 0xf3240313#32, 0x03233313#32, 0x00030663#32, 0x00300313#32, 0x00038067#32, 0x0284b303#32, 0x00038067#32, 0xe64a0313#32,
  0x02031263#32, 0xf3240313#32, 0x03233313#32, 0x00030c63#32, 0x00006337#32, 0x09030313#32, 0x0384be03#32, 0x01c30333#32, 0x00008067#32, 0x0384b303#32,
  0x00008067#32, 0xe64a0793#32, 0x02079263#32, 0xf3240793#32, 0x0327b793#32, 0x00078c63#32, 0x000067b7#32, 0x09078793#32, 0x0384be03#32, 0x01c787b3#32,
  0x00008067#32, 0x0384b783#32, 0x00008067#32, 0xe64a0793#32, 0x02079263#32, 0xf3240793#32, 0x0327b793#32, 0x00078c63#32, 0x000067b7#32, 0x09078793#32,
  0x0204be03#32, 0x01c787b3#32, 0x00008067#32, 0x0204b783#32, 0x00008067#32, 0xe64a0313#32, 0x02031463#32, 0xf9940313#32, 0x01933313#32, 0x00030e63#32,
  0x003e1293#32, 0x00006337#32, 0x09030313#32, 0x0784be03#32, 0x01c30333#32, 0x00008067#32, 0x0784b303#32, 0x00008067#32]
def CODE_KG_ms_f : List (BitVec 32) := [
  0x06113c23#32, 0x00641313#32, 0x00698333#32, 0x00033603#32, 0x00833683#32, 0x01033703#32, 0x02033783#32, 0x02833803#32, 0x03033883#32, 0x0304b503#32,
  0x414403b3#32, 0x03039393#32, 0x007965b3#32, 0x010c9313#32, 0x00650533#32, 0xba8ff0ef#32, 0x07813083#32, 0xb6cff06f#32]
def CODE_kg_root : List (BitVec 32) := CODE_pk_chain ++ [0x00063283#32, 0xb41fe06f#32]
def keygenCode : List (BitVec 32) :=
  CODE_kg_start ++ CODE_kg_patch_tail ++ CODE_ms_go ++ CODE_ms_search ++ CODE_ms_base ++ CODE_ms_kids ++ CODE_ms_hjoin ++ CODE_ms_htip ++ CODE_ms_append ++ CODE_ms_link ++ CODE_ms_mark ++ CODE_ms_twins ++ CODE_ms_pair ++ CODE_ms_next_pair ++ CODE_ms_read ++ CODE_kg_prefix ++ CODE_hout_nodem ++ CODE_hash_merge_m ++ CODE_run_chain ++ CODE_kg_rodec ++ CODE_mulmod ++ CODE_coefs ++ CODE_poly_at ++ CODE_leaf_pos ++ CODE_ht_leaf ++ CODE_ht_tree ++ CODE_fold_buf ++ CODE_run_fold ++ CODE_KG_fold_go ++ CODE_KG_tip_pad ++ CODE_kg_root ++ CODE_ms_fix ++ CODE_KG_ms_f
def kroBytes : List Byte := [
  9#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 156#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 28#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  22#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 43#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 143#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  116#8, 211#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 191#8, 188#8, 19#8, 0#8, 0#8, 0#8, 0#8, 0#8, 28#8, 193#8, 249#8, 144#8, 1#8, 0#8, 0#8, 0#8,
  36#8, 37#8, 252#8, 45#8, 192#8, 53#8, 122#8, 108#8, 155#8, 141#8, 44#8, 100#8, 112#8, 163#8, 0#8, 0#8, 149#8, 58#8, 11#8, 47#8, 106#8, 156#8, 125#8, 200#8,
  0#8, 0#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 56#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 224#8, 45#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 156#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  128#8, 93#8, 14#8, 0#8, 0#8, 0#8, 0#8, 0#8, 64#8, 81#8, 5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 92#8, 28#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  255#8, 255#8, 7#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 128#8, 219#8, 255#8, 255#8, 255#8, 255#8, 255#8, 22#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 50#8, 254#8, 111#8, 0#8, 0#8, 0#8, 0#8, 0#8, 128#8, 219#8, 255#8, 255#8, 255#8, 255#8, 255#8, 192#8, 60#8, 31#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  112#8, 25#8, 1#8, 0#8, 0#8, 0#8, 0#8, 0#8, 221#8, 5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 255#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 96#8, 219#8, 0#8, 0#8, 0#8, 0#8, 0#8, 11#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 50#8, 252#8, 95#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 128#8, 219#8, 0#8, 0#8, 0#8, 0#8, 0#8, 64#8, 213#8, 36#8, 0#8, 0#8, 0#8, 0#8, 0#8, 96#8, 102#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  34#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 127#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 160#8, 219#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  10#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 50#8, 248#8, 79#8, 0#8, 0#8, 0#8, 0#8, 0#8, 192#8, 219#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  64#8, 203#8, 40#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 39#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 208#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  31#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 240#8, 219#8, 0#8, 0#8, 0#8, 0#8, 0#8, 8#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 50#8, 240#8, 63#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8, 64#8, 247#8, 41#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  160#8, 29#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 158#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 31#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 0#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8, 8#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 50#8, 224#8, 47#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 32#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8, 64#8, 191#8, 43#8, 0#8, 0#8, 0#8, 0#8, 0#8, 128#8, 22#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  120#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 15#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 64#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  7#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 50#8, 192#8, 31#8, 0#8, 0#8, 0#8, 0#8, 0#8, 96#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  64#8, 79#8, 44#8, 0#8, 0#8, 0#8, 0#8, 0#8, 96#8, 21#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 114#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  15#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 96#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8, 7#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  0#8, 50#8, 128#8, 15#8, 0#8, 0#8, 0#8, 0#8, 144#8, 136#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8, 64#8, 111#8, 63#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  64#8, 2#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 12#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  32#8, 233#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8, 3#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 50#8, 0#8, 255#8, 255#8, 255#8, 255#8, 255#8,
  32#8, 241#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8, 64#8, 255#8, 66#8, 0#8, 0#8, 0#8, 0#8, 0#8, 120#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  5#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 32#8, 241#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8,
  3#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 50#8, 0#8, 254#8, 255#8, 255#8, 255#8, 255#8, 224#8, 250#8, 220#8, 0#8, 0#8, 0#8, 0#8, 0#8]
def kroWords : List (BitVec 64) := [
  0x9#64, 0x19c#64, 0x1c#64, 0x16#64, 0x2b#64, 0x18f#64, 0xd374#64, 0x13bcbf#64,
  0x190f9c11c#64, 0x6c7a35c02dfc2524#64, 0xa370642c8d9b#64, 0xc87d9c6a2f0b3a95#64, 0x10000#64, 0x138#64, 0x2de0#64, 0x0#64,
  0x19c#64, 0x5#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64,
  0xe5d80#64, 0x55140#64, 0x1c5c#64, 0x7ffff#64, 0xffffffffffdb8000#64, 0x16#64, 0x6ffe3200#64, 0xffffffffffdb8000#64,
  0x1f3cc0#64, 0x11970#64, 0x5dd#64, 0xff#64, 0xdb6000#64, 0xb#64, 0x5ffc3200#64, 0xdb8000#64,
  0x24d540#64, 0x6660#64, 0x222#64, 0x7f#64, 0xdba000#64, 0xa#64, 0x4ff83200#64, 0xdbc000#64,
  0x28cb40#64, 0x2700#64, 0xd0#64, 0x1f#64, 0xdbf000#64, 0x8#64, 0x3ff03200#64, 0xdc0000#64,
  0x29f740#64, 0x1da0#64, 0x9e#64, 0x1f#64, 0xdc0000#64, 0x8#64, 0x2fe03200#64, 0xdc2000#64,
  0x2bbf40#64, 0x1680#64, 0x78#64, 0xf#64, 0xdc4000#64, 0x7#64, 0x1fc03200#64, 0xdc6000#64,
  0x2c4f40#64, 0x1560#64, 0x72#64, 0xf#64, 0xdc6000#64, 0x7#64, 0xf803200#64, 0xdc8890#64,
  0x3f6f40#64, 0x240#64, 0xc#64, 0x0#64, 0xdce920#64, 0x3#64, 0xffffffffff003200#64, 0xdcf120#64,
  0x42ff40#64, 0x78#64, 0x5#64, 0x0#64, 0xdcf120#64, 0x3#64, 0xfffffffffe003200#64, 0xdcfae0#64]
def keygenImage : Image := ⟨keygenCode, kroBytes⟩
theorem keygen_byteSize : keygenImage.byteSize = 6780 := by decide +kernel
theorem dataBase_keygen : dataBase keygenImage = 0xfffd00 := by decide +kernel
abbrev MS_STATE : Nat := 0x110000
abbrev MS_STATE_END : Nat := 0x130000
abbrev MS_HL : Nat := 0x118000
abbrev MS_MARK : Nat := 0x124000
abbrev MS_ES : Nat := 0x130000
abbrev MS_SA : Nat := 0x146000
abbrev MS_SB : Nat := 0x58c000
abbrev MS_ENT_END : Nat := 0x58c000
abbrev MS_HN : Nat := 0x172000
abbrev MS_ENT : Nat := 0x190000
abbrev MS_TAB : Nat := 0x5b8000
abbrev MS_TAB_END : Nat := 0xdd3000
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
abbrev KG_PC_kg_patch_tail : BitVec 64 := 0x1088#64
theorem codeAt_KG_kg_patch_tail : CodeAt keygenImage KG_PC_kg_patch_tail CODE_kg_patch_tail := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 34).take 4 = CODE_kg_patch_tail := by decide +kernel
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
abbrev KG_PC_kg_prefix : BitVec 64 := 0x1ab4#64
theorem codeAt_KG_kg_prefix : CodeAt keygenImage KG_PC_kg_prefix CODE_kg_prefix := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 685).take 12 = CODE_kg_prefix := by decide +kernel
  exact h ▸ List.take_prefix 12 (keygenImage.code.drop 685)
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
abbrev KG_PC_kg_rodec : BitVec 64 := 0x1c1c#64
theorem codeAt_KG_kg_rodec : CodeAt keygenImage KG_PC_kg_rodec CODE_kg_rodec := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 775).take 21 = CODE_kg_rodec := by decide +kernel
  exact h ▸ List.take_prefix 21 (keygenImage.code.drop 775)
abbrev KG_PC_mulmod : BitVec 64 := 0x1c70#64
theorem codeAt_KG_mulmod : CodeAt keygenImage KG_PC_mulmod CODE_mulmod := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 796).take 50 = CODE_mulmod := by decide +kernel
  exact h ▸ List.take_prefix 50 (keygenImage.code.drop 796)
abbrev KG_PC_coefs : BitVec 64 := 0x1d38#64
theorem codeAt_KG_coefs : CodeAt keygenImage KG_PC_coefs CODE_coefs := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 846).take 80 = CODE_coefs := by decide +kernel
  exact h ▸ List.take_prefix 80 (keygenImage.code.drop 846)
abbrev KG_PC_poly_at : BitVec 64 := 0x1e78#64
theorem codeAt_KG_poly_at : CodeAt keygenImage KG_PC_poly_at CODE_poly_at := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 926).take 21 = CODE_poly_at := by decide +kernel
  exact h ▸ List.take_prefix 21 (keygenImage.code.drop 926)
abbrev KG_PC_leaf_pos : BitVec 64 := 0x1ecc#64
theorem codeAt_KG_leaf_pos : CodeAt keygenImage KG_PC_leaf_pos CODE_leaf_pos := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 947).take 7 = CODE_leaf_pos := by decide +kernel
  exact h ▸ List.take_prefix 7 (keygenImage.code.drop 947)
abbrev KG_PC_ht_leaf : BitVec 64 := 0x1ee8#64
theorem codeAt_KG_ht_leaf : CodeAt keygenImage KG_PC_ht_leaf CODE_ht_leaf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 954).take 109 = CODE_ht_leaf := by decide +kernel
  exact h ▸ List.take_prefix 109 (keygenImage.code.drop 954)
abbrev KG_PC_ht_tree : BitVec 64 := 0x209c#64
theorem codeAt_KG_ht_tree : CodeAt keygenImage KG_PC_ht_tree CODE_ht_tree := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1063).take 87 = CODE_ht_tree := by decide +kernel
  exact h ▸ List.take_prefix 87 (keygenImage.code.drop 1063)
abbrev KG_PC_fold_buf : BitVec 64 := 0x21f8#64
theorem codeAt_KG_fold_buf : CodeAt keygenImage KG_PC_fold_buf CODE_fold_buf := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1150).take 7 = CODE_fold_buf := by decide +kernel
  exact h ▸ List.take_prefix 7 (keygenImage.code.drop 1150)
abbrev KG_PC_run_fold : BitVec 64 := 0x2214#64
theorem codeAt_KG_run_fold : CodeAt keygenImage KG_PC_run_fold CODE_run_fold := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1157).take 79 = CODE_run_fold := by decide +kernel
  exact h ▸ List.take_prefix 79 (keygenImage.code.drop 1157)
abbrev KG_PC_fold_go : BitVec 64 := 0x2350#64
theorem codeAt_KG_fold_go : CodeAt keygenImage KG_PC_fold_go CODE_KG_fold_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1236).take 1 = CODE_KG_fold_go := by decide +kernel
  exact h ▸ List.take_prefix 1 (keygenImage.code.drop 1236)
abbrev KG_PC_tip_pad : BitVec 64 := 0x2354#64
theorem codeAt_KG_tip_pad : CodeAt keygenImage KG_PC_tip_pad CODE_KG_tip_pad := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1237).take 36 = CODE_KG_tip_pad := by decide +kernel
  exact h ▸ List.take_prefix 36 (keygenImage.code.drop 1237)
abbrev KG_PC_ms_fix : BitVec 64 := 0x2534#64
theorem codeAt_KG_ms_fix : CodeAt keygenImage KG_PC_ms_fix CODE_ms_fix := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1357).take 128 = CODE_ms_fix := by decide +kernel
  exact h ▸ List.take_prefix 128 (keygenImage.code.drop 1357)
abbrev KG_PC_ms_f : BitVec 64 := 0x2734#64
theorem codeAt_KG_ms_f : CodeAt keygenImage KG_PC_ms_f CODE_KG_ms_f := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 1485).take 18 = CODE_KG_ms_f := by decide +kernel
  exact h ▸ List.take_prefix 18 (keygenImage.code.drop 1485)
end ShrincsGolfCandidate.S2769.Machine
