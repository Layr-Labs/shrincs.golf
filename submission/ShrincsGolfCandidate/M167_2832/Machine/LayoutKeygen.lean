import ShrincsGolfCandidate.M167_2832.Machine.Images
import ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Images ShrincsGolfCandidate.M167_2832.Machine.Rv

abbrev CKPT_BASE        : BitVec 64 := 0xfff580#64
abbrev CKPT_A_BASE      : BitVec 64 := 0xfff580#64
abbrev CKPT_B_BASE      : BitVec 64 := 0xfff680#64
abbrev DATA_BASE        : BitVec 64 := 0xfff700#64
abbrev ADDR_HBUF        : BitVec 64 := 0x1000#64
abbrev ADDR_HOUT        : BitVec 64 := 0x1040#64
abbrev ADDR_R97         : BitVec 64 := 0x1060#64
abbrev ADDR_CTRS        : BitVec 64 := 0x1070#64
abbrev ADDR_CARRY_REM   : BitVec 64 := 0x1090#64
abbrev ADDR_POS         : BitVec 64 := 0x10e0#64
abbrev ADDR_UINIT       : BitVec 64 := 0x1110#64
abbrev ADDR_LEAVES      : BitVec 64 := 0x1120#64
abbrev ADDR_OWNERS      : BitVec 64 := 0x1180#64
abbrev ADDR_BGS_RK      : BitVec 64 := 0x11e0#64
abbrev ADDR_BGS_DIGS    : BitVec 64 := 0x1240#64
abbrev ADDR_WOTS_DIGS   : BitVec 64 := 0x1260#64
abbrev ADDR_MID128      : BitVec 64 := 0x1320#64
abbrev ADDR_AUTH_TOP    : BitVec 64 := 0x1340#64
abbrev ADDR_AUTH0       : BitVec 64 := 0x1360#64
abbrev ADDR_TOP_TARGET  : BitVec 64 := 0x1380#64
abbrev ADDR_SIGN_STATE  : BitVec 64 := 0x13c0#64
abbrev ADDR_WBUF        : BitVec 64 := 0x1600#64
abbrev ADDR_SMALL_LIMBS : BitVec 64 := 0x1800#64
abbrev ADDR_SMALL_DIGS  : BitVec 64 := 0x1a00#64
abbrev ADDR_NARR        : BitVec 64 := 0x2000#64
abbrev ADDR_DP0_A       : BitVec 64 := 0x10000#64
abbrev ADDR_DP0_B       : BitVec 64 := 0x28000#64
abbrev ADDR_CUM_A       : BitVec 64 := 0x40000#64
abbrev ADDR_L3_HEAP     : BitVec 64 := 0x50000#64
abbrev ADDR_BGS_ROWA    : BitVec 64 := 0xa0000#64
abbrev ADDR_BGS_ROWB    : BitVec 64 := 0xa4000#64
abbrev ADDR_BGS_TOP     : BitVec 64 := 0x5c000#64
abbrev ADDR_BGS_CUR     : BitVec 64 := 0x5c200#64
abbrev ADDR_BGS_EDGE    : BitVec 64 := 0x5c400#64
abbrev ADDR_SG_AUTH     : BitVec 64 := 0x5c600#64
abbrev ADDR_SG_CHAINS   : BitVec 64 := 0x5c800#64
abbrev ADDR_BAD_L3      : BitVec 64 := 0x60000#64
abbrev ADDR_BAD_L2      : BitVec 64 := 0x61000#64
abbrev RO_HT_META       : BitVec 64 := 0x0#64
abbrev RO_HMSG_CONSTS   : BitVec 64 := 0x200#64
abbrev RO_BGS_META      : BitVec 64 := 0x240#64
abbrev RO_SW_BASE       : BitVec 64 := 0x260#64
abbrev RO_SMALL_HEAD    : BitVec 64 := 0x3c0#64

/-! ### KG labels and shared core `CodeAt` slices -/
abbrev KG_PC_kg_start        : BitVec 64 := 0x1000#64
abbrev KG_PC_hout_node_c1    : BitVec 64 := 0x102c#64
abbrev KG_PC_hout_nodem      : BitVec 64 := 0x105c#64
abbrev KG_PC_hash_merge_m    : BitVec 64 := 0x1090#64
abbrev KG_PC_run_chain       : BitVec 64 := 0x10e0#64
abbrev KG_PC_ht_leaf         : BitVec 64 := 0x1194#64
abbrev KG_PC_pis_starts      : BitVec 64 := 0x1380#64
abbrev KG_PC_ht_pad_subtree  : BitVec 64 := 0x1494#64
abbrev KG_PC_build_l3_heap   : BitVec 64 := 0x157c#64
abbrev KG_PC_hout_e0         : BitVec 64 := 0x16e8#64
abbrev KG_PC_rep_nodem_e1    : BitVec 64 := 0x16f4#64
abbrev KG_PC_rep_nodem_e2    : BitVec 64 := 0x174c#64
abbrev KG_PC_bl3_levels_p2   : BitVec 64 := 0x17dc#64

def CODE_kg_start : List (BitVec 32) := [
  0x00100513#32, 0x578000ef#32, 0x000012b7#32, 0x04028293#32, 0x0002b303#32, 0x0082b383#32, 0x02603023#32, 0x02703423#32,
  0x00100293#32, 0x00000513#32, 0x00000073#32
]
theorem codeAt_KG_kg_start : CodeAt keygenImage 0x1000#64 CODE_kg_start := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 0).take 11 = CODE_kg_start := by decide +kernel
  exact h ▸ List.take_prefix 11 (keygenImage.code.drop 0)

def CODE_hout_node_c1 : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b303#32, 0x02d37333#32, 0x00759593#32, 0x0075d593#32,
  0x03931393#32, 0x0075e5b3#32, 0x00735613#32, 0x00008067#32
]
theorem codeAt_KG_hout_node_c1 : CodeAt keygenImage 0x102c#64 CODE_hout_node_c1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 11).take 12 = CODE_hout_node_c1 := by decide +kernel
  exact h ▸ List.take_prefix 12 (keygenImage.code.drop 11)

def CODE_hout_nodem_body : List (BitVec 32) := [
  0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b303#32, 0x02737333#32, 0x01059593#32, 0x0105d593#32,
  0x03031313#32, 0x0065e5b3#32, 0x00000613#32, 0x00008067#32
]
def CODE_hout_nodem_KG : List (BitVec 32) := [
  0x68c0006f#32, 0x000012b7#32, 0x04028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b303#32, 0x02737333#32, 0x01059593#32,
  0x0105d593#32, 0x03031313#32, 0x0065e5b3#32, 0x00000613#32, 0x00008067#32
]
theorem codeAt_KG_hout_nodem : CodeAt keygenImage 0x105c#64 CODE_hout_nodem_KG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 23).take 13 = CODE_hout_nodem_KG := by decide +kernel
  exact h ▸ List.take_prefix 13 (keygenImage.code.drop 23)
theorem codeAt_KG_hout_nodem_body : CodeAt keygenImage 0x1060#64 CODE_hout_nodem_body := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 24).take 12 = CODE_hout_nodem_body := by decide +kernel
  exact h ▸ List.take_prefix 12 (keygenImage.code.drop 24)

def CODE_hout_e0_li : List (BitVec 32) := [
  0x000083b7#32, 0x70038393#32
]
def CODE_e1_fin_li : List (BitVec 32) := [
  0x000043b7#32, 0x38038393#32
]
def CODE_rep_nodem_e1_body : List (BitVec 32) := [
  0x00053303#32, 0x40030313#32, 0x40030313#32, 0x01831313#32, 0x01835313#32, 0x00653023#32, 0x00063303#32, 0x00863383#32,
  0x00653823#32, 0x00753c23#32, 0x01063303#32, 0x01863383#32, 0x02653023#32, 0x02753423#32, 0x02053823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00000073#32
]
def CODE_rep_nodem_e2_body : List (BitVec 32) := [
  0x00053303#32, 0x40030313#32, 0x40030313#32, 0x01831313#32, 0x01835313#32, 0x00653023#32, 0x00063303#32, 0x00863383#32,
  0x00653823#32, 0x00753c23#32, 0x01063303#32, 0x01863383#32, 0x02653023#32, 0x02753423#32, 0x02053823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00000073#32, 0x00053303#32, 0x00100393#32, 0x02139393#32, 0x00730333#32, 0x00653023#32,
  0x00063303#32, 0x00863383#32, 0x00653823#32, 0x00753c23#32, 0x01063303#32, 0x01863383#32, 0x02653023#32, 0x02753423#32,
  0x00000073#32, 0x000033b7#32, 0xd0038393#32
]
def CODE_hash_merge_m : List (BitVec 32) := [
  0x00001337#32, 0x00189393#32, 0x00e3e3b3#32, 0x02839393#32, 0x007563b3#32, 0x00733023#32, 0x00b33423#32, 0x00c33823#32,
  0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00008067#32
]
theorem codeAt_KG_hash_merge_m : CodeAt keygenImage 0x1090#64 CODE_hash_merge_m := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 36).take 20 = CODE_hash_merge_m := by decide +kernel
  exact h ▸ List.take_prefix 20 (keygenImage.code.drop 36)

def CODE_run_chain : List (BitVec 32) := [
  0x0a080863#32, 0x00050e13#32, 0x00058e93#32, 0x00060f13#32, 0x00001537#32, 0x00e53423#32, 0x02053023#32, 0x02053423#32,
  0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x08700713#32, 0x00079663#32,
  0x00088463#32, 0x08f00713#32, 0x02179313#32, 0x0066e6b3#32, 0x00100893#32, 0x02189893#32, 0x028f1393#32, 0x0076e333#32,
  0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x01063f83#32, 0x02efffb3#32,
  0x08700713#32, 0x007e9e93#32, 0x007ede93#32, 0x039f9393#32, 0x007eeeb3#32, 0x007fdf13#32, 0x011686b3#32, 0xfff80813#32,
  0xfa081ce3#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x00008067#32
]
theorem codeAt_KG_run_chain : CodeAt keygenImage 0x10e0#64 CODE_run_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 56).take 45 = CODE_run_chain := by decide +kernel
  exact h ▸ List.take_prefix 45 (keygenImage.code.drop 56)

def CODE_ht_leaf : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x05813423#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32,
  0x00000c13#32, 0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32,
  0x00040513#32, 0x00048593#32, 0x00090613#32, 0x000a0693#32, 0x00001737#32, 0x61070713#32, 0x00400793#32, 0x170000ef#32,
  0x00000d93#32, 0x004d9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x00000613#32,
  0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098863#32, 0x06d13423#32, 0x000012b7#32,
  0x26028293#32, 0x003d9313#32, 0x006282b3#32, 0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32,
  0x00000793#32, 0x00100893#32, 0xe65ff0ef#32, 0x0005d2b7#32, 0x80028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x06813683#32, 0x00048713#32, 0x07813783#32, 0x07013803#32, 0x00100893#32, 0xe31ff0ef#32,
  0x0180006f#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00100893#32, 0xe19ff0ef#32, 0x004d9293#32, 0x00001337#32,
  0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34de4e3#32,
  0x00001537#32, 0x60050513#32, 0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32,
  0x00736333#32, 0x00653023#32, 0x00953423#32, 0x00000293#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x349010ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x04813c03#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00000013#32
]
def CODE_ht_leaf_KG : List (BitVec 32) := [
  0xf8010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x05813423#32, 0x07b13023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32,
  0x00000c13#32, 0x000012b7#32, 0x60028293#32, 0x00001337#32, 0x78030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32,
  0x00040513#32, 0x00048593#32, 0x00090613#32, 0x000a0693#32, 0x00001737#32, 0x61070713#32, 0x00400793#32, 0x170000ef#32,
  0x00000d93#32, 0x004d9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00033503#32, 0x00833583#32, 0x00000613#32,
  0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098863#32, 0x06d13423#32, 0x000012b7#32,
  0x26028293#32, 0x003d9313#32, 0x006282b3#32, 0x0002b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32,
  0x00000793#32, 0x00100893#32, 0xe65ff0ef#32, 0x0005d2b7#32, 0x80028293#32, 0x005d9313#32, 0x006282b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x06813683#32, 0x00048713#32, 0x07813783#32, 0x07013803#32, 0x00100893#32, 0xe31ff0ef#32,
  0x0180006f#32, 0x00048713#32, 0x00000793#32, 0x000a8813#32, 0x00100893#32, 0xe19ff0ef#32, 0x004d9293#32, 0x00001337#32,
  0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34de4e3#32,
  0x00001537#32, 0x60050513#32, 0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32,
  0x00736333#32, 0x00653023#32, 0x00953423#32, 0x00000293#32, 0x18000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32,
  0x3c0000ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x04813c03#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32, 0x00000013#32
]
theorem codeAt_KG_ht_leaf : CodeAt keygenImage 0x1194#64 CODE_ht_leaf_KG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 101).take 123 = CODE_ht_leaf_KG := by decide +kernel
  exact h ▸ List.take_prefix 123 (keygenImage.code.drop 101)

def CODE_pis_starts : List (BitVec 32) := [
  0x00001837#32, 0x00c51313#32, 0x01061393#32, 0x00736333#32, 0x00136313#32, 0x00683023#32, 0x00b83423#32, 0x01003383#32,
  0x00783823#32, 0x01803383#32, 0x00783c23#32, 0x02083023#32, 0x02083423#32, 0x02083823#32, 0x02083c23#32, 0x00000293#32,
  0x00080513#32, 0x04000593#32, 0x04080613#32, 0x00000073#32, 0x100003b7#32, 0x00736333#32, 0x00683023#32, 0x02080613#32,
  0x00000073#32, 0x04083303#32, 0x00683023#32, 0x04883303#32, 0x00683423#32, 0x05083303#32, 0x00683823#32, 0x05883303#32,
  0x00683c23#32, 0x00000893#32, 0x03083503#32, 0x03883583#32, 0x02080f13#32, 0x00000313#32, 0x00000393#32, 0x00088e13#32,
  0x00500e93#32, 0x001e7293#32, 0x00028663#32, 0x00a34333#32, 0x00b3c3b3#32, 0x03f5d293#32, 0x00159593#32, 0x03f55f93#32,
  0x01f5e5b3#32, 0x00151513#32, 0x405002b3#32, 0x0872f293#32, 0x00554533#32, 0x001e5e13#32, 0xfffe8e93#32, 0xfc0e94e3#32,
  0x000f3283#32, 0x00534533#32, 0x008f3283#32, 0x0053c5b3#32, 0xff0f0f13#32, 0xfb0f70e3#32, 0x00f892b3#32, 0x00e282b3#32,
  0x00a2b023#32, 0x00b2b423#32, 0x00188893#32, 0xf6d8eee3#32, 0x00008067#32
]
theorem codeAt_KG_pis_starts : CodeAt keygenImage 0x1380#64 CODE_pis_starts := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 224).take 69 = CODE_pis_starts := by decide +kernel
  exact h ▸ List.take_prefix 69 (keygenImage.code.drop 224)

def CODE_ht_pad_subtree : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x00050f13#32, 0x00058e93#32, 0x00060f93#32, 0x00068e13#32, 0x001f8313#32, 0x006e1333#32,
  0x000012b7#32, 0x00100393#32, 0x00cf1713#32, 0x00e3e3b3#32, 0x01031713#32, 0x00e3e3b3#32, 0x0072b023#32, 0x01d2b423#32,
  0x01003703#32, 0x01803783#32, 0x00e2b823#32, 0x00f2bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x01063783#32, 0x01863803#32,
  0x00000893#32, 0x00863683#32, 0x00063603#32, 0x00000713#32, 0x20000513#32, 0x00cf1313#32, 0x00656533#32, 0x010e1313#32,
  0x00656533#32, 0x01cf9313#32, 0x00656533#32, 0x000e8593#32, 0xb4dff0ef#32, 0x001f7293#32, 0x00528293#32, 0x005fe663#32,
  0x6bd010ef#32, 0x0080006f#32, 0x121010ef#32, 0x00013083#32, 0x01010113#32, 0x00008067#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32
]
def CODE_ht_pad_subtree_KG : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32, 0x00050f13#32, 0x00058e93#32, 0x00060f93#32, 0x00068e13#32, 0x001f8313#32, 0x006e1333#32,
  0x000012b7#32, 0x00100393#32, 0x00cf1713#32, 0x00e3e3b3#32, 0x01031713#32, 0x00e3e3b3#32, 0x0072b023#32, 0x01d2b423#32,
  0x01003703#32, 0x01803783#32, 0x00e2b823#32, 0x00f2bc23#32, 0x0202b023#32, 0x0202b423#32, 0x0202b823#32, 0x0202bc23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32, 0x01063783#32, 0x01863803#32,
  0x00000893#32, 0x00863683#32, 0x00063603#32, 0x00000713#32, 0x20000513#32, 0x00cf1313#32, 0x00656533#32, 0x010e1313#32,
  0x00656533#32, 0x01cf9313#32, 0x00656533#32, 0x000e8593#32, 0xb4dff0ef#32, 0x001f7293#32, 0x00528293#32, 0x005fe663#32,
  0x1f8000ef#32, 0x0080006f#32, 0x198000ef#32, 0x00013083#32, 0x01010113#32, 0x00008067#32, 0x00000013#32, 0x00000013#32,
  0x00000013#32, 0x00000013#32
]
theorem codeAt_KG_ht_pad_subtree : CodeAt keygenImage 0x1494#64 CODE_ht_pad_subtree_KG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 293).take 58 = CODE_ht_pad_subtree_KG := by decide +kernel
  exact h ▸ List.take_prefix 58 (keygenImage.code.drop 293)

def CODE_build_l3_heap : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00050413#32, 0x00000493#32, 0x1a600913#32, 0x1a600993#32, 0x00050a37#32, 0x0334f263#32, 0x00300513#32, 0x00000593#32,
  0x00048613#32, 0x00000693#32, 0x01600713#32, 0x02a00793#32, 0xbc9ff0ef#32, 0x0140006f#32, 0x00300513#32, 0x00000593#32,
  0x00048613#32, 0xeb5ff0ef#32, 0x20048293#32, 0x00529293#32, 0x005a02b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x00148493#32, 0xfb24e8e3#32, 0x6b10106f#32, 0x10000913#32, 0x00000993#32, 0x01390ab3#32, 0x006a9293#32, 0x005a02b3#32,
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00003537#32, 0x20050513#32,
  0x01099313#32, 0x00656533#32, 0x01c49313#32, 0x00656533#32, 0x00000593#32, 0xa41ff0ef#32, 0x029010ef#32, 0x005a9293#32,
  0x005a02b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x00198993#32, 0xfb29e0e3#32, 0x00195913#32, 0x00148493#32,
  0x00800293#32, 0xf854e6e3#32, 0x04040063#32, 0x040a3603#32, 0x048a3683#32, 0x050a3703#32, 0x060a3783#32, 0x068a3803#32,
  0x070a3883#32, 0x00000513#32, 0x00c51513#32, 0x08050513#32, 0x00c51513#32, 0x00350513#32, 0x00c51513#32, 0x20050513#32,
  0x00000593#32, 0x9d1ff0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x04010113#32, 0x00008067#32
]
def CODE_build_l3_heap_KG : List (BitVec 32) := [
  0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x00050413#32, 0x00000493#32, 0x1a600913#32, 0x1a600993#32, 0x00050a37#32, 0x0334f263#32, 0x00300513#32, 0x00000593#32,
  0x00048613#32, 0x00000693#32, 0x01600713#32, 0x02a00793#32, 0xbc9ff0ef#32, 0x0140006f#32, 0x00300513#32, 0x00000593#32,
  0x00048613#32, 0xeb5ff0ef#32, 0x20048293#32, 0x00529293#32, 0x005a02b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x00148493#32, 0xfb24e8e3#32, 0x1d80006f#32, 0x10000913#32, 0x00000993#32, 0x01390ab3#32, 0x006a9293#32, 0x005a02b3#32,
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00003537#32, 0x20050513#32,
  0x01099313#32, 0x00656533#32, 0x01c49313#32, 0x00656533#32, 0x00000593#32, 0xa41ff0ef#32, 0x431010ef#32, 0x005a9293#32,
  0x005a02b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32, 0x00198993#32, 0xfb29e0e3#32, 0x00195913#32, 0x00148493#32,
  0x00800293#32, 0xf854e6e3#32, 0x04040063#32, 0x040a3603#32, 0x048a3683#32, 0x050a3703#32, 0x060a3783#32, 0x068a3803#32,
  0x070a3883#32, 0x00000513#32, 0x00c51513#32, 0x08050513#32, 0x00c51513#32, 0x00350513#32, 0x00c51513#32, 0x20050513#32,
  0x00000593#32, 0x9d1ff0ef#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32,
  0x03013a83#32, 0x04010113#32, 0x00008067#32
]
theorem codeAt_KG_build_l3_heap : CodeAt keygenImage 0x157c#64 CODE_build_l3_heap_KG := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 351).take 91 = CODE_build_l3_heap_KG := by decide +kernel
  exact h ▸ List.take_prefix 91 (keygenImage.code.drop 351)

def CODE_kg_hout_e0 : List (BitVec 32) := [
  0x000083b7#32, 0x70038393#32, 0x971ff06f#32
]
theorem codeAt_KG_hout_e0 : CodeAt keygenImage 0x16e8#64 CODE_kg_hout_e0 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 442).take 3 = CODE_kg_hout_e0 := by decide +kernel
  exact h ▸ List.take_prefix 3 (keygenImage.code.drop 442)
def CODE_kg_rep_nodem_e1 : List (BitVec 32) := [
  0x00053303#32, 0x40030313#32, 0x40030313#32, 0x01831313#32, 0x01835313#32, 0x00653023#32, 0x00063303#32, 0x00863383#32,
  0x00653823#32, 0x00753c23#32, 0x01063303#32, 0x01863383#32, 0x02653023#32, 0x02753423#32, 0x02053823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00000073#32, 0x000043b7#32, 0x38038393#32, 0x919ff06f#32
]
theorem codeAt_KG_rep_nodem_e1 : CodeAt keygenImage 0x16f4#64 CODE_kg_rep_nodem_e1 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 445).take 22 = CODE_kg_rep_nodem_e1 := by decide +kernel
  exact h ▸ List.take_prefix 22 (keygenImage.code.drop 445)
def CODE_kg_rep_nodem_e2 : List (BitVec 32) := [
  0x00053303#32, 0x40030313#32, 0x40030313#32, 0x01831313#32, 0x01835313#32, 0x00653023#32, 0x00063303#32, 0x00863383#32,
  0x00653823#32, 0x00753c23#32, 0x01063303#32, 0x01863383#32, 0x02653023#32, 0x02753423#32, 0x02053823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00000073#32, 0x00053303#32, 0x00100393#32, 0x02139393#32, 0x00730333#32, 0x00653023#32,
  0x00063303#32, 0x00863383#32, 0x00653823#32, 0x00753c23#32, 0x01063303#32, 0x01863383#32, 0x02653023#32, 0x02753423#32,
  0x00000073#32, 0x000033b7#32, 0xd0038393#32, 0x889ff06f#32
]
theorem codeAt_KG_rep_nodem_e2 : CodeAt keygenImage 0x174c#64 CODE_kg_rep_nodem_e2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 467).take 36 = CODE_kg_rep_nodem_e2 := by decide +kernel
  exact h ▸ List.take_prefix 36 (keygenImage.code.drop 467)
def CODE_kg_bl3_levels_p2 : List (BitVec 32) := [
  0x00000493#32, 0x10000913#32, 0x1a600a93#32, 0x001ada93#32, 0x00000993#32, 0x01390fb3#32, 0x006f9293#32, 0x005a02b3#32,
  0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32, 0x00003537#32, 0x20050513#32,
  0x01099313#32, 0x00656533#32, 0x01c49313#32, 0x00656533#32, 0x00000593#32, 0x861ff0ef#32, 0x00600293#32, 0x0054e663#32,
  0xf11ff0ef#32, 0x0080006f#32, 0xeb1ff0ef#32, 0x01390fb3#32, 0x005f9293#32, 0x005a02b3#32, 0x00a2b023#32, 0x00b2b423#32,
  0x00c2b823#32, 0x00198993#32, 0xf959e6e3#32, 0x001af293#32, 0x02028a63#32, 0x00300513#32, 0x00000593#32, 0x00048613#32,
  0x000a8693#32, 0xc15ff0ef#32, 0x01590fb3#32, 0x005f9293#32, 0x005a02b3#32, 0x00a2b023#32, 0x00b2b423#32, 0x00c2b823#32,
  0x001a8a93#32, 0x00195913#32, 0x00148493#32, 0x00800293#32, 0xf254eee3#32, 0xdd5ff06f#32
]
theorem codeAt_KG_bl3_levels_p2 : CodeAt keygenImage 0x17dc#64 CODE_kg_bl3_levels_p2 := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 503).take 54 = CODE_kg_bl3_levels_p2 := by decide +kernel
  exact h ▸ List.take_prefix 54 (keygenImage.code.drop 503)

/-- `rep_nodem_e1` at `base`: 19-insn repeat-hash body, then 2-4 step finish loading `t2 = mHi 1 = 17280`
    and jumping into `CODE_hout_nodem_body` (`hout_nodem + 4`). -/
structure Rep1At (image : ShrincsGolf.Riscv.Image) (base : BitVec 64) : Prop where
  body : CodeAt image base CODE_rep_nodem_e1_body
  red : ∃ hb, CodeAt image hb CODE_hout_nodem_body ∧
    (∀ s : RiscvZkvm.Rv64.MachineState, s.pc = base + 76#64 →
      ∃ st cyc t, st ≤ 4 ∧ cyc ≤ 4 ∧ Steps image s st cyc t ∧
        t.pc = hb ∧ t.getReg .x7 = BitVec.ofNat 64 (mHi 1) ∧
        (∀ r : RiscvZkvm.Rv64.Reg, r ≠ .x7 → t.getReg r = s.getReg r) ∧
        (∀ a, t.getMem a = s.getMem a))

/-- `rep_nodem_e2` at `base`: 35-insn 2-call repeat-hash body (loading `t2 = mHi 2 = 11520`),
    followed by a `jal zero` jump into `CODE_hout_nodem_body` (`hout_nodem + 4`). -/
structure Rep2At (image : ShrincsGolf.Riscv.Image) (base : BitVec 64) : Prop where
  body : CodeAt image base CODE_rep_nodem_e2_body
  red : ∃ hb, CodeAt image hb CODE_hout_nodem_body ∧
    (∀ s : RiscvZkvm.Rv64.MachineState, s.pc = base + 140#64 →
      ∃ off, fetch image s = some (.base (.JAL .x0 off)) ∧
        s.pc + RiscvZkvm.Rv64.signExtend21 off = hb)

end ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
