import ShrincsGolfCandidate.Match.Machine.SignVm
import ShrincsGolfCandidate.Match.Machine.BootPack
import ShrincsGolfCandidate.Match.Machine.RvsPack
namespace ShrincsGolfCandidate.S2769.Machine.SignVmBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.SignVm
open NttBoot Survive WDp
private abbrev W := BitVec.ofNat 64
private abbrev MS := MachineState
private abbrev SS := SafeSteps
private abbrev MEO := MemEqOutside
private abbrev RP := RegsPreserved
private abbrev DA := DataAt
private abbrev sGI := signGuestImage
private abbrev bvN := @bv_ofNat_toNat_of_lt
private abbrev ssE := @SafeSteps.of_eq
private abbrev jD := @joinData
private abbrev lLA := @List.length_append
private abbrev oS := @Option.some.injEq
private abbrev oB := @Option.bind_some
private abbrev bA := @Bool.and_eq_true
private abbrev mMP := @MachineState.getMem_setPC
private abbrev mMR := @MachineState.getMem_setReg
private abbrev mRP := @MachineState.getReg_setPC
private abbrev fT := DpBoot.fixedTail
private abbrev rBD := rawBootData
private abbrev dF := DpBoot.folds
private abbrev dT := DpBoot.tables
private abbrev b2W := bytesToWordLE
private abbrev pdD := PairedDisk.dataBytes
private abbrev pdB := PairedDisk.block
private abbrev pdM := PairedDisk.metadata
private abbrev pdK := PairedDisk.constants
private abbrev pdL := PairedDisk.literals
private abbrev gEq := @List.getElem?_eq_getElem
private abbrev bNT := @Bool.not_eq_true'
private abbrev dEF := @decide_eq_false_iff_not
private abbrev bEF := @beq_eq_false_iff_ne
private abbrev bAF := @Bool.and_eq_false_iff
private abbrev sE21 := signExtend21
private abbrev RW := List (Reg × Word)
private abbrev Rng := List (Nat × Nat)
private abbrev LB := List Byte
private abbrev L32 := List (BitVec 32)
local macro "d!" : term => `(by decide)
local macro "dk!" : term => `(by decide +kernel)
local macro "o!" : term => `(by omega)
local macro "s!" : term => `(by simp)
local macro "so!" : term => `(by simp; omega)
local macro "ih!" : term => `(fun _ h => h)
local macro "hl!" h:term:max : term => `(by rw [$h:term]; try decide)
local macro "ic!" r:ident : term => `(by interval_cases $r <;> decide)
local macro "ev!" : tactic => `(tactic| simp only [SymState.toState_getReg, RegFile.get, E.eval, BinOp.eval])
local macro "sp!" : tactic => `(tactic| simp only [SymState.toState_pc])
local macro "bSt!" r:term:max s:term:max p:term : term =>
  `(($r).st.toState $s (($r).pc.eval $s + ($p - 0x1000#64)))
local macro "jSt!" u:term:max imm:term : term =>
  `((($u).setReg .x1 (($u).pc + 4#64)).setPC (($u).pc + sE21 $imm))
local macro "rPc!" u:term:max h1:term:max h2:term:max p:term : term =>
  `(by rw [$h1:term]; change (($u).pc + 4#64) &&& ~~~1#64 = $p; rw [$h2:term]; decide)
local macro "jPc!" u:term:max h:term:max "(" imm:term "," tgt:term ")" : term =>
  `(by change ($u).pc + sE21 $imm = $tgt; rw [$h:term]; decide)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
inductive T4 (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 : T4 α)
def T4.rep {α : Type} (v : α) : Nat → T4 α
  | 0 => .leaf v
  | d + 1 => let c := T4.rep v d; .node c c c c
def T4.get {α : Type} : Nat → T4 α → Nat → α
  | _, .leaf v, _ => v
  | 0, .node c0 _ _ _, _ => c0.get 0 0
  | d + 1, .node c0 c1 c2 c3, i =>
    match i % 4 with
    | 0 => c0.get d (i / 4) | 1 => c1.get d (i / 4) | 2 => c2.get d (i / 4) | _ => c3.get d (i / 4)
def T4.set {α : Type} : Nat → T4 α → Nat → α → T4 α
  | 0, _, _, v => .leaf v
  | d + 1, .leaf w, i, v =>
    let c := T4.rep w d
    match i % 4 with
    | 0 => .node (c.set d (i / 4) v) c c c | 1 => .node c (c.set d (i / 4) v) c c
    | 2 => .node c c (c.set d (i / 4) v) c | _ => .node c c c (c.set d (i / 4) v)
  | d + 1, .node c0 c1 c2 c3, i, v =>
    match i % 4 with
    | 0 => .node (c0.set d (i / 4) v) c1 c2 c3 | 1 => .node c0 (c1.set d (i / 4) v) c2 c3
    | 2 => .node c0 c1 (c2.set d (i / 4) v) c3 | _ => .node c0 c1 c2 (c3.set d (i / 4) v)
theorem T4.get_rep {α : Type} (v : α) :
    ∀ (d i : Nat), (T4.rep v d).get d i = v
  | 0, _ => rfl
  | d + 1, i => by
    simp only [T4.rep, T4.get]
    have hm : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := o!
    rcases hm with h | h | h | h <;> rw [h] <;> exact T4.get_rep v d (i / 4)
theorem T4.get_set {α : Type} :
    ∀ (d : Nat) (t : T4 α) (i j : Nat) (v : α), i < 4 ^ d → j < 4 ^ d →
      (t.set d i v).get d j = if i = j then v else t.get d j
  | 0, _, i, j, v, hi, hj => by have : i = j := by simp at hi hj; omega
                                simp [T4.set, T4.get, this]
  | d + 1, t, i, j, v, hi, hj => by
    have hi' : i / 4 < 4 ^ d := by rw [pow_succ'] at hi; omega
    have hj' : j / 4 < 4 ^ d := by rw [pow_succ'] at hj; omega
    have hmi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := o!
    have hmj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := o!
    cases t with
    | leaf w =>
      simp only [T4.set, T4.get]
      rcases hmi with h1 | h1 | h1 | h1 <;> rcases hmj with h2 | h2 | h2 | h2 <;> simp only [h1, h2, T4.get]
      all_goals first
        | (rw [T4.get_set d _ (i / 4) (j / 4) v hi' hj', T4.get_rep]
           by_cases he : i = j
           · rw [if_pos he, if_pos o!]
           · rw [if_neg he, if_neg o!])
        | (rw [T4.get_rep, if_neg o!])
    | node c0 c1 c2 c3 =>
      simp only [T4.set, T4.get]
      rcases hmi with h1 | h1 | h1 | h1 <;> rcases hmj with h2 | h2 | h2 | h2 <;> simp only [h1, h2, T4.get]
      all_goals first
        | (rw [T4.get_set d _ (i / 4) (j / 4) v hi' hj']
           by_cases he : i = j
           · rw [if_pos he, if_pos o!]
           · rw [if_neg he, if_neg o!])
        | (rw [if_neg o!])
def T4.ofLA {α : Type} (d : Nat) : Nat → T4 α → List α → T4 α
  | _, t, [] => t
  | k, t, x :: xs => T4.ofLA d (k + 1) (t.set d k x) xs
def T4.ofL {α : Type} (d : Nat) (defv : α) (xs : List α) : T4 α := T4.ofLA d 0 (.leaf defv) xs
theorem T4.get_ofLA {α : Type} (d : Nat) :
    ∀ (xs : List α) (k : Nat) (t : T4 α) (i : Nat), k + xs.length ≤ 4 ^ d → i < 4 ^ d →
      (T4.ofLA d k t xs).get d i = if h : k ≤ i ∧ i < k + xs.length then xs[i - k]'o! else t.get d i
  | [], k, t, i, _, _ => by simp [T4.ofLA]
  | x :: xs, k, t, i, hlen, hi => by
    simp only [T4.ofLA, List.length_cons] at hlen ⊢
    rw [T4.get_ofLA d xs (k + 1) (t.set d k x) i o! hi]
    by_cases h1 : k + 1 ≤ i ∧ i < k + 1 + xs.length
    · rw [dif_pos h1, dif_pos o!]; simp [show i - k = (i - (k + 1)) + 1 by omega]
    · rw [dif_neg h1, T4.get_set d t k i x o! hi]
      by_cases h2 : k = i
      · subst h2; rw [if_pos rfl, dif_pos o!]; simp
      · rw [if_neg h2, dif_neg o!]
theorem T4.get_ofL {α : Type} (d : Nat) (defv : α) (xs : List α)
    (hlen : xs.length ≤ 4 ^ d) (i : Nat) (hi : i < xs.length) : (T4.ofL d defv xs).get d i = xs[i]'hi := by
  unfold T4.ofL; rw [T4.get_ofLA d xs 0 (.leaf defv) i o! o!, dif_pos ⟨Nat.zero_le _, o!⟩]; simp
abbrev MEM_BASE : Nat := 0xfd4000
abbrev MEM_WORDS : Nat := 22528
abbrev BOOT_PC_BASE : Nat := 0x26f0
abbrev BOOT_WORD_OFF : Nat := 1468
abbrev BOOT_CODE_LEN : Nat := 742
abbrev BOOT_EXIT_PC : Word := 0x2b64#64
private abbrev MB := MEM_BASE
private abbrev MW := MEM_WORDS
local macro "uMB!" : tactic => `(tactic| unfold MB MEM_BASE at *)
local macro "uMW!" : tactic => `(tactic| unfold MB MW MEM_BASE MEM_WORDS MEMORY_BYTES at *)
def nWA : Nat → Nat → L32 → L32
  | 0, _, acc => acc
  | n + 1, m, acc => nWA n (m >>> 32) (BitVec.ofNat 32 m :: acc)
def nW32 (n m : Nat) : L32 := nWA n m []
def bWs : L32 :=
  nW32 256 0xfd8db700010513000d8593074006134e8000ef000d851300fea5b74c058593004006134d4000ef00ff25b758858593002006134c4000ef00ffd5b7f7058593002006134b4000ef058d811300008f3704800f9302a006130070069300ff4537c90505136b8000ef03500613006006936ac000ef29ad851300fea5b7cc05859370c000ef00ff55b7a405859302b006130080091362c000ef18f007935b8000ef00ff65372285051302a006130be0069317a007130d20079359c000ef18f00793594000ef03600613007009135f4000ef1bc00793580000ef03500613578000ef00fea5b74e058593007009135d4000ef1b700793560000ef1c100793558000ef00ff9537e30505133c1006133ec000ef95858513035006130d5006931a80071318c00793530000ef00050a930ef006133c8000ef000a85130350061318c006931dc007131c10079350c000ef23ed87933c8000ef07cd851300ff35b7970585936b8000ef00ffd4b7f804849300fd8d37040d04132bcd0d932c2d051300000593004006130060069300044703001447830024480300344883000dc903001d8d930069599303f979130019f29302028063000462830054a023050012b7904282930054a2230004b423010484930044041300000a1341490ab300000b13416a8bb3411b8c33000c546300000c1300080c9301784463000b8c93098cce63008b1e93014eeeb3010c1313006eeeb3418b833301831313006eeeb30010031325c001ef04028663254001ef0002886300200313248001ef00029c63240001ef0002846340600333006606330240006f000006130000031300500393220001ef006292b30056663300130313fe7318e30006031300030a6301d4a02300448493fff30313fe031ae3ff0102b7005e8eb3001c0c13f98cd4e3001b0b130167c463f56ad0e3001a0a1301474463f34956e30029f2930002846300448493fff68693ec0696e3128d041336000293020292930054b0230004b4230104849313cc3537761505132b0485930004861300a4b0230004b42301048493feb49ae31bd002930012f31300030863000463830076302300440413010606130012d293fe0292e300046383fe74b02300446383fe74b823008407930127869301c684130000071303800613fe070293000294630804849314c001ef17c000ef0074b02300848493fec712e3dc048293080283130002b3831072b0230802b3831802b50300a3c3b31872b02300828293fe6292e30130039308733823001003930a733c230f033383560383930e73382300ff273756870713fc04b38300773023fd04b38300773423ff04b38300773c2300500313104000ef00773823088485930e8000ef000006130030059300261293005782b30002e38300161293005782b300c2c303020313130063e3b3 ++
  nW32 256 0xd2c303038313130063e3b30074b0230084849300160613fcb614e30474bc23ff84849306048593000613b78083839300300313020312930053e3b30383131300900293038292930053e3b30074b023006383b300848493feb49ae300848493010005b7058000ef00fea137cc010113fe013c23000368730035d293005502b30002c2830075fe1301c2d2b30012f293001585930001806700175293005682b30002c30300177293002292930053533300f3731300170713000180670004b02300848493feb49ce3000080670000039302030263000005130004428300a292b30053e3b30014041300850513fff30313fe0314e30000806700361293005582b3000533030065b0230085051300858593fe5598e3000080670000899300fd483701e78693000007133c080593024006130d8000ef004003b7440802934c0803130002be03007e0e3301c2b0230082be03407e0e3301c2b42302028293fe6292e304e782930567831306c000ef438805132f88059301500613f81ff0ef2808059300f00613084000ef044000ef4b8805132388059300500613f61ff0ef1408059301f00613064000ef024000ef1b0805130708059301600613f41ff0ef0008059300e00613044000ef000980670567829305c783130002ce03003e5e93003e9e9301d58eb3007e7e13ffce0e13016e1e13000ebf0301cf0f3301eeb02300128293fc629ae3000080670000089300058f93e89ff1ef001313130067833300035e033ffe7e9300ae5e13010e1e1301de6e3300a89e9301de6e3302ce1e13420e5e1301cfb023008f8f9300188893fcc892e3000080670005881300000393000002930002831300d2c46340570333003313130065033300033303006383b302c2c06340c2833300d3446340670333003313130065033300033303406383b30075b0230085859300128293faf29ce3000805130007869300c70733fff707130000806700008993003602930012d293001003130065b02300858593fff28293fe029ae3000585130065b0230085859300130313fe667ae300060693fff607130017171300c707b3001787930017d793f49ff0effff90913fe0916e3000980670090071300015283002101130005202300450513000033375c0303130006039300000e1302de7e33001e0e1300f2fe9301de0e3300fe7e130042d29301cf1eb301d3633303fe0eb3006e8eb301d5202300450513fff38393fc0396e3fff70713fa0712e3000520230045051300008067000008130080061300a00f1300900f930000069340d608b30060071340e882b305f2f8630082929300d2e2b3010713130062e2b300385313006503330003438300134e03008e1e1301c3e3b300787e9301d3d3b30073f39300438393003808130055a02300458593fff38393fe039ae3fff70713 ++
  nW32 230 0xfa0754e300168693f9f6cce300160613f9e646e3000080670365079307b50213096506930000071300000613000588130205859300261293005502b30002e983013830230070093700c5033307434b03002b1b9300900c13fff603930003946300a00c1300100393018393b3001b9c93407c8cb300100a1300200a930000089300000d13000a8d93016acc63000b0d93016a9463001a9a93001b1b130080006f001a9a9302089463ffd603930003986300100e1300080eb700c0006f0102ee0307834e8301c838230300006f005003930078d8630007de030027879300c0006f00024e0300120213bb1ff1ef00131393007503b30203de83020e939301c3e3b30075b023020993930123e3b30075b423057a446300100393018393b3007a4663407a03b300c0006f417a03b3019383b300c61f13100f0f1301039413008f6f330480049302938fb3000d4437008f8fb3018004130540006f00000f930000049320400f1300000413040882630010039301a393b3407a03b30103939300c61f13200f0f13007f6f3341ac03b3fff3839301c39393007f6f3302800413ffd60393000394630300041303c4043301000393ffd601130001186300800393000884630200039303d383b31bc001ef01e5b82301f5bc230225b02302039113008161330225b4230295b823414d81330225bc2317c001ef00188893000d8a130020039301a393b3007a1463001d0d13001b9393e67a4ae3ff898393ffd6011300011463fe8983930078342301183c230016061300400393de764ce30040061300700937009e09b700000693004607130006966301c56e0304c0006f00c6da6300169293005502b30542de030380006f40c682b3ffc6031300131313006503330002966306035e0301c0006fffd283930003966300300e1300c0006f0053033306d34e03fff602930256d26300068313003003930073446300300313001313130065033306635e830200006f005696631b000e930140006f0036029300100e930056c46300000e930000041300068c630280041300360293005694630180041303c40433004e9393080001ef0010049300d494b301c5b02301d5b4230125b8230135bc230285b0230275b4230225b8230295bc2300048113038001ef00168693f0e6c8e30016061300700293ee564ae301050293020503130002e3830075b0230042829300858593fe6298e300008067040585930281043300890933027103b3007989b30001806700000113000e866341d0013303d1713300018067
theorem bWsE : (signGuestCode.drop BOOT_WORD_OFF).take BOOT_CODE_LEN = bWs := dk!
theorem bWsL : bWs.length = BOOT_CODE_LEN := by
  rw [← bWsE, List.length_take, List.length_drop, signGuestCode_len]; decide
def nBA : Nat → Nat → LB → LB
  | 0, _, acc => acc
  | n + 1, m, acc => nBA n (m >>> 8) (BitVec.ofNat 8 m :: acc)
def nB (n m : Nat) : LB := nBA n m []
def rBL : LB := nB 928 0x2e60491b2d1fb5a1ce17e11309bb00006025ff006017ff01e00fff008803ff00e56ac535ae524025ca9ca8fbf3bb0000007fd73fffff173fffff173fffff000008080600090c1100070706030506070506060705040608080000020004000500770f580249e7592549470000020003000500660f470338e6481438262033ad0060efb000c09bad0000ec980054c9140034750f00dae213001f3d110000000100100020002400360040004800800000010004df26090de80346027f25cd0cde03420214283a0def0348025c1cdd052202da0057251d0d5e04de007500140393013f0150003804400120001d061505120580f88067485a50ec79493f08d97547475109090303fa7c493f08a079798c0d0d05059a692312a09935321111009a79231290482313110100df2b0400ada4f503cb679906e514fd62992233023f5ee86ae514fd625ce00f050016e0090406080806060705090c110004010405032d211021128586238221112112858626822101001284862602756353830900021536bb01e0b70ca0f9ad5c013d9c660d98cfa7052608df1bf4bb969abe1a524857ae90c1ff0002e02588c1ff00b0b3ff350ae00309162b8e01b7dd02354c6fa40107400efdf7ac4bb944e6111de09bf4de9fb3d81838d2b881ff001013c0038028207bff00b06eff2a037c0215d40a024c1c003c96b4537f7ead06020bd6957d943b981ec977b35a001e08ef00001013f80260058d39f9ff3f83eea9cba2f57f6f7c1401fa0eec0efa150601650ec33203d07e01158817b1d0c8ffff800807180300480838103412401b442030243c28382d44402c8028a030d83800221c3e2cb27e1152aa6d1042aa8d1162aa7d1032a92ceb1721a5da06c2b27e1152aa6d1042aa8d1162aa7d20bc7e1152aa6d200f171a222a5d656a0f131b235d630b90b0922471922449922449922449a2a4d14a925900902d00200140042002b4680389914949490848a64b32db62b41569091a0871520ae8495140a0804001a1801400d900901580126043609a4d56e64266252568d6ac64890a0da2d226ada86449a569a415252505424949211525a549492105920b49b692f9d098165191ca8af940d256a21569232528490b6989122590224a434949a5490150d134d00034920b311724d992691b51822cc9c2b49568455a490945d256a2254a54008896285152695240a5804043a3088da68eaf6e3e98abd3ab976d92a7ddeaa48594d0a4332fadccec47e9892d639956c89454aa6d64897634918789aa26ada422071f6c020400000000
theorem rBE : rBD = rBL := dk!
def bMs : List (Option Micro) := bWs.map fun w => decodeInstruction w >>= classify
def bcT : T4 (Option Micro) := T4.ofL 5 none bMs
theorem bMsL : bMs.length = BOOT_CODE_LEN := by simp only [bMs, List.length_map, bWsL]
theorem bcT_get {idx : Nat} (hidx : idx < BOOT_CODE_LEN) {m : Micro} (h : bcT.get 5 idx = some m) :
    ∃ i, decodeInstruction (signGuestCode[BOOT_WORD_OFF + idx]'(by
        rw [signGuestCode_len]; dsimp [BOOT_WORD_OFF, BOOT_CODE_LEN] at hidx ⊢; omega)) = some i ∧ classify i = some m := by
  unfold bcT at h
  rw [T4.get_ofL 5 none bMs (by rw [bMsL]; decide) idx (by rw [bMsL]; exact hidx)] at h
  simp only [bMs, List.getElem_map] at h
  have hw_eq : bWs[idx]'(by rw [bWsL]; exact hidx) =
      signGuestCode[BOOT_WORD_OFF + idx]'(by rw [signGuestCode_len]; dsimp [BOOT_WORD_OFF, BOOT_CODE_LEN] at hidx ⊢; omega) := by
    have h1 := congrArg (fun l => l[idx]?) bWsE
    rw [List.getElem?_take_of_lt hidx, List.getElem?_drop,
      gEq (by rw [signGuestCode_len]; dsimp [BOOT_WORD_OFF, BOOT_CODE_LEN] at hidx ⊢; omega),
      gEq (by rw [bWsL]; exact hidx)] at h1
    exact Option.some.inj h1.symm
  rw [hw_eq] at h
  cases hd : decodeInstruction (signGuestCode[BOOT_WORD_OFF + idx]'(by
      rw [signGuestCode_len]; dsimp [BOOT_WORD_OFF, BOOT_CODE_LEN] at hidx ⊢; omega)) with
  | none => simp [hd] at h
  | some i => simp only [hd, Bind.bind, oB] at h; exact ⟨i, rfl, h⟩
structure CS where
  pc : Word
  regs : T4 Word
  regMask : Nat
  mem : T4 (Option Word)
def hR (mask : Nat) (r : Reg) : Bool := ((mask >>> r.toNat) &&& 1) == 1
def gRC (cs : CS) (r : Reg) : Option Word :=
  if r == .x0 then some 0#64 else if hR cs.regMask r then some (cs.regs.get 3 r.toNat) else none
def sRC (cs : CS) (r : Reg) (v : Word) : T4 Word × Nat :=
  if r == .x0 then (cs.regs, cs.regMask) else (cs.regs.set 3 r.toNat v, cs.regMask ||| (1 <<< r.toNat))
def eSC (cs : CS) : Src → Option Word
  | .reg r => gRC cs r | .imm v => some v | .pc => some cs.pc
def iR (wr : Rng) (al : Nat) : Bool :=
  wr.any fun r => decide (r.1 ≤ al) && decide (al + 8 ≤ r.2)
def cStp (wr : Rng) (code : T4 (Option Micro)) (cs : CS) : Option CS := do
  let pcN := cs.pc.toNat
  if !(BOOT_PC_BASE ≤ pcN && pcN % 4 == 0) then none
  else
    let idx := (pcN - BOOT_PC_BASE) / 4
    if !(idx < BOOT_CODE_LEN) then none
    else
      let m ← code.get 5 idx
      match m with
      | .alu rd op a b =>
        let va ← eSC cs a; let vb ← eSC cs b; let sr := sRC cs rd (op.eval va vb)
        some ⟨cs.pc + 4#64, sr.1, sr.2, cs.mem⟩
      | .load k rd rs off =>
        let vr ← gRC cs rs; let addr := vr + off; let aN := addr.toNat; let w := k.width
        if !(MB ≤ aN && aN + w ≤ MEMORY_BYTES && aN % w == 0) then none
        else
          let al := (aN / 8) * 8; let word ← cs.mem.get 8 ((al - MB) / 8)
          let sr := sRC cs rd (k.fromWord word (aN % 8))
          some ⟨cs.pc + 4#64, sr.1, sr.2, cs.mem⟩
      | .store k rs1 rs2 off =>
        let v1 ← gRC cs rs1; let v2 ← gRC cs rs2; let addr := v1 + off; let aN := addr.toNat; let w := k.width
        if !(MB ≤ aN && aN + w ≤ MEMORY_BYTES && aN % w == 0) then none
        else
          let al := (aN / 8) * 8
          if !(iR wr al) then none
          else
            let idxM := (al - MB) / 8
            match k with
            | .d => some ⟨cs.pc + 4#64, cs.regs, cs.regMask, cs.mem.set 8 idxM (some v2)⟩
            | _ =>
              let oldw ← cs.mem.get 8 idxM
              some ⟨cs.pc + 4#64, cs.regs, cs.regMask, cs.mem.set 8 idxM (some (k.merge oldw (aN % 8) v2))⟩
      | .branch op rs1 rs2 off =>
        let v1 ← gRC cs rs1; let v2 ← gRC cs rs2
        some ⟨if op.eval v1 v2 then cs.pc + off else cs.pc + 4#64, cs.regs, cs.regMask, cs.mem⟩
      | .jal rd off => let sr := sRC cs rd (cs.pc + 4#64); some ⟨cs.pc + off, sr.1, sr.2, cs.mem⟩
      | .jalr rd rs off =>
        let vr ← gRC cs rs; let sr := sRC cs rd (cs.pc + 4#64)
        some ⟨(vr + off) &&& ~~~1#64, sr.1, sr.2, cs.mem⟩
def kPow (f : CS → Option CS) : Nat → CS → Option CS
  | 0, cs => some cs
  | n + 1, cs =>
    if (n + 1) % 2 = 0 then
      match kPow f ((n + 1) / 2) cs with | none => none | some mid => kPow f ((n + 1) / 2) mid
    else
      match kPow f ((n + 1) / 2) cs with
      | none => none
      | some mid => match kPow f ((n + 1) / 2) mid with | none => none | some mid2 => f mid2
termination_by n => n
structure CM (cs : CS) (g : MS) : Prop where
  pcEq : g.pc = cs.pc
  regsEq : ∀ r : Reg, r ≠ .x0 → hR cs.regMask r = true → g.getReg r = cs.regs.get 3 r.toNat
  memEq : ∀ idx < MW, ∀ w, cs.mem.get 8 idx = some w → g.getMem (W (MB + 8 * idx)) = w
theorem rLt (r : Reg) : r.toNat < 64 := by cases r <;> decide
theorem rEq {r₁ r₂ : Reg} (h : r₁.toNat = r₂.toNat) : r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> first | rfl | (simp [Reg.toNat] at h)
theorem gRCs {cs g r v} (hm : CM cs g) (h : gRC cs r = some v) : g.getReg r = v := by
  unfold gRC at h
  by_cases hx : (r == .x0) = true
  · simp only [hx, ↓reduceIte, oS] at h; have hr0 : r = .x0 := beq_iff_eq.mp hx; subst hr0; rw [← h]; rfl
  · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
    have hne : r ≠ .x0 := fun he => hx (beq_iff_eq.mpr he)
    split at h
    · rename_i hhas; simp only [oS] at h; rw [← h]; exact hm.regsEq r hne hhas
    · cases h
theorem eSCs {cs g a v} (hm : CM cs g) (h : eSC cs a = some v) : a.eval g = v := by
  cases a with
  | reg r => exact gRCs hm h
  | imm w => simp only [eSC, oS] at h; exact h
  | pc => simp only [eSC, oS] at h; exact hm.pcEq.trans h
theorem hRob (mask : Nat) (rd r : Reg) :
    hR (mask ||| (1 <<< rd.toNat)) r = true ↔ r = rd ∨ hR mask r = true := by
  unfold hR
  have h1 : ∀ x : Nat, ((x &&& 1) == 1) = true ↔ x.testBit 0 = true := fun x => by simp [Nat.testBit_zero, Nat.and_one_is_mod]
  rw [h1, h1, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_zero, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  by_cases he : r = rd
  · subst he; simp
  · have hne : rd.toNat ≠ r.toNat := fun h => he (rEq h.symm)
    by_cases hlt : r.toNat < rd.toNat
    · simp [he, show ¬ (rd.toNat ≤ r.toNat) by omega]
    · have hgt : r.toNat - rd.toNat ≠ 0 := o!
      simp [he, show (1 : Nat).testBit (r.toNat - rd.toNat) = false by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 2 ^ (r.toNat - rd.toNat) ≥ 2 := Nat.le_self_pow hgt 2
        have : 1 / 2 ^ (r.toNat - rd.toNat) = 0 := Nat.div_eq_of_lt o!; simp [this]]
theorem sRCm {cs g rd v npc} (hm : CM cs g) :
    CM ⟨npc, (sRC cs rd v).1, (sRC cs rd v).2, cs.mem⟩ ((g.setReg rd v).setPC npc) := by
  refine ⟨rfl, fun r hr hhas => ?_, fun idx hi w hw => ?_⟩
  · unfold sRC at hhas ⊢
    by_cases h0 : (rd == .x0) = true
    · simp only [h0, ↓reduceIte] at hhas ⊢; have hrd : rd = .x0 := beq_iff_eq.mp h0; subst hrd
      rw [mRP, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]; exact hm.regsEq r hr hhas
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hhas ⊢
      have hne0 : rd ≠ .x0 := fun he => h0 (beq_iff_eq.mpr he)
      rw [T4.get_set 3 cs.regs rd.toNat r.toNat v (rLt rd) (rLt r), mRP]
      by_cases heq : r = rd
      · subst heq; rw [if_pos rfl, MachineState.getReg_setReg_eq hne0]
      · have hneN : rd.toNat ≠ r.toNat := fun h => heq (rEq h.symm)
        rw [if_neg hneN, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm heq)]
        rcases (hRob cs.regMask rd r).mp hhas with rfl | hold
        · exact absurd rfl heq
        · exact hm.regsEq r hr hold
  · rw [mMP, mMR]; exact hm.memEq idx hi w hw
theorem a2D (a : Word) : alignToDword a = W ((a.toNat / 8) * 8) := by
  apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bvN (by have := a.isLt; omega)]; omega
theorem bOm (a : Word) : byteOffset a = a.toNat % 8 := by
  unfold byteOffset; rw [BitVec.toNat_and, show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem lRd (k : LoadKind) (g : MS) (addr : Word) (hal : addr.toNat % k.width = 0) :
    k.read g addr = k.fromWord (g.getMem (alignToDword addr)) (addr.toNat % 8) := by
  cases k with
  | d =>
    have h8 : addr.toNat % 8 = 0 := hal
    have ha : alignToDword addr = addr := by apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
    rw [ha]; rfl
  | w | wu | h | hu | b | bu => rw [LoadKind.read_sub g addr _ d!, bOm]
theorem sdW (g : MS) (addr v : Word) (h8 : addr.toNat % 8 = 0) :
    StoreKind.d.write g addr v = g.setMem (alignToDword addr) v := by
  have ha : alignToDword addr = addr := by apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
  rw [ha]; rfl
theorem sWr (k : StoreKind) (g : MS) (addr v : Word) (hal : addr.toNat % k.width = 0) :
    k.write g addr v = g.setMem (alignToDword addr) (k.merge (g.getMem (alignToDword addr)) (addr.toNat % 8) v) := by
  cases k with
  | d =>
    have h8 : addr.toNat % 8 = 0 := hal
    have ha : alignToDword addr = addr := by apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
    rw [ha]; rfl
  | w | h | b => rw [StoreKind.write_sub g addr v _ d!, bOm]
theorem sfM {wr : Rng} {cs : CS} {g : MS} {idxM : Nat} {nw : Word}
    (hm : CM cs g) (hidx_lt : idxM < MW) (hin : iR wr (MB + 8 * idxM) = true) :
    CM ⟨cs.pc + 4#64, cs.regs, cs.regMask, cs.mem.set 8 idxM (some nw)⟩
      ((g.setMem (W (MB + 8 * idxM)) nw).setPC (cs.pc + 4#64)) ∧
    MEO wr g ((g.setMem (W (MB + 8 * idxM)) nw).setPC (cs.pc + 4#64)) := by
  refine ⟨⟨rfl, fun r hr hhas => hm.regsEq r hr hhas, fun j hj w hgw => ?_⟩, fun q hq => ?_⟩
  · rw [T4.get_set 8 cs.mem idxM j (some nw) (by clear * - hidx_lt; dsimp [MW, MEM_WORDS] at hidx_lt; omega)
      (by clear * - hj; dsimp [MW, MEM_WORDS] at hj; omega)] at hgw
    change (g.setMem (W (MB + 8 * idxM)) nw).getMem (W (MB + 8 * j)) = w
    by_cases he : idxM = j
    · subst he; rw [if_pos rfl, oS] at hgw; subst hgw; simp [MachineState.setMem, MachineState.getMem]
    · rw [if_neg he] at hgw
      have hne : W (MB + 8 * j) ≠ W (MB + 8 * idxM) := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [bvN (by dsimp [MB, MW, MEM_BASE, MEM_WORDS] at hj ⊢; omega),
            bvN (by dsimp [MB, MW, MEM_BASE, MEM_WORDS] at hidx_lt ⊢; omega)] at ht; omega
      rw [setMem_getMem_ne g _ hne]; exact hm.memEq j hj w hgw
  · change (g.setMem (W (MB + 8 * idxM)) nw).getMem q = g.getMem q
    have hne : q ≠ W (MB + 8 * idxM) := by
      rintro rfl
      have hto : (W (MB + 8 * idxM)).toNat = MB + 8 * idxM :=
        bvN (by dsimp [MB, MW, MEM_BASE, MEM_WORDS] at hidx_lt ⊢; omega)
      unfold iR at hin; obtain ⟨r, hr_mem, hr_c⟩ := List.any_eq_true.mp hin
      simp only [bA, decide_eq_true_eq] at hr_c
      have hqr := hq r hr_mem; rw [hto] at hqr; omega
    exact setMem_getMem_ne g _ hne
theorem ssS {wr : Rng} {cs cs' : CS} {g : MS} {instr : Instruction}
    {k : StoreKind} {rs1 rs2 : Reg} {off v1 v2 : Word} {idxM : Nat}
    (hm : CM cs g) (hfetch : fetch sGI g = some instr)
    (hcl : classify instr = some (.store k rs1 rs2 off))
    (hreg1 : g.getReg rs1 = v1) (hreg2 : g.getReg rs2 = v2)
    (hacc : accessValid (v1 + off) k.width = true) (ha_mod : (v1 + off).toNat % k.width = 0)
    (hsafe : SafeWord (v1 + off)) (hidx_lt : idxM < MW)
    (hal_eq : alignToDword (v1 + off) = W (MB + 8 * idxM))
    (hin' : iR wr (MB + 8 * idxM) = true)
    (hs : (do let oldw ← cs.mem.get 8 idxM; some ⟨cs.pc + 4#64, cs.regs, cs.regMask, cs.mem.set 8 idxM (some (k.merge oldw ((v1 + off).toNat % 8) v2))⟩) = some cs') :
    ∃ g' c, SS sGI g 1 c g' ∧ CM cs' g' ∧ MEO wr g g' := by
  dsimp only [Bind.bind] at hs
  cases hmw : cs.mem.get 8 idxM with
  | none => simp only [hmw, Option.bind_none] at hs; cases hs
  | some oldw =>
    simp only [hmw, oB, oS] at hs; subst hs
    have hold : g.getMem (alignToDword (v1 + off)) = oldw := by rw [hal_eq]; exact hm.memEq idxM hidx_lt oldw hmw
    have hwr : k.write g (v1 + off) v2 = g.setMem (W (MB + 8 * idxM)) (k.merge oldw ((v1 + off).toNat % 8) v2) := by
      rw [sWr k g (v1 + off) v2 ha_mod, hold, hal_eq]
    have hord : ordinaryStep g instr = some ((g.setMem (W (MB + 8 * idxM)) (k.merge oldw ((v1 + off).toNat % 8) v2)).setPC (cs.pc + 4#64)) := by
      rw [classify_sound hcl, Micro.exec, hreg1, hreg2, if_pos hacc, hwr, hm.pcEq]; rfl
    obtain ⟨hm', hf'⟩ := sfM hm hidx_lt hin' (nw := k.merge oldw ((v1 + off).toNat % 8) v2)
    exact ⟨_, _, SafeSteps.step hfetch hord (classify_safe hcl (by dsimp only [microSafe]; rw [hreg1]; exact hsafe)) (SafeSteps.refl _), hm', hf'⟩
theorem cStp_sound {wr : Rng} {cs cs' : CS} {g : MS}
    (hm : CM cs g) (hs : cStp wr bcT cs = some cs') :
    ∃ g' c, SS sGI g 1 c g' ∧ CM cs' g' ∧ MEO wr g g' := by
  unfold cStp at hs; try dsimp only at hs
  split at hs
  · cases hs
  · rename_i hpc_cond
    simp only [bNT, bAF, dEF, bEF, not_or, not_not] at hpc_cond
    have ⟨hpc_lo, hpc_mod⟩ := hpc_cond; try dsimp only at hs
    split at hs
    · cases hs
    · rename_i hidx_cond
      simp only [bNT, dEF, not_not] at hidx_cond
      cases hget : bcT.get 5 ((cs.pc.toNat - BOOT_PC_BASE) / 4) with
      | none => simp [hget] at hs
      | some m =>
        simp only [hget, Bind.bind, oB] at hs
        obtain ⟨instr, hdec, hcl⟩ := bcT_get hidx_cond hget
        have hfetch : fetch sGI g = some instr := by
          unfold fetch
          have hlo1000 : 0x1000 ≤ cs.pc.toNat := by dsimp [BOOT_PC_BASE] at hpc_lo; omega
          rw [hm.pcEq, if_pos ⟨hlo1000, hpc_mod⟩]
          have hidx_eq : (cs.pc.toNat - 0x1000) / 4 = BOOT_WORD_OFF + (cs.pc.toNat - BOOT_PC_BASE) / 4 := by
            dsimp [BOOT_WORD_OFF, BOOT_PC_BASE] at hpc_lo hpc_mod ⊢; omega
          have hlt : (cs.pc.toNat - 0x1000) / 4 < sGI.code.length := by
            rw [hidx_eq]; change _ < signGuestCode.length; rw [signGuestCode_len]
            dsimp [BOOT_WORD_OFF, BOOT_CODE_LEN] at hidx_cond ⊢; omega
          rw [gEq hlt]; simpa [hidx_eq, signGuestImage] using hdec
        cases m with
        | alu rd op a b =>
          cases ha : eSC cs a with
          | none => simp [ha] at hs
          | some va =>
            cases hb : eSC cs b with
            | none => simp [ha, hb] at hs
            | some vb =>
              simp only [ha, hb, oB, oS] at hs; subst hs
              have hord : ordinaryStep g instr = some ((g.setReg rd (op.eval va vb)).setPC (cs.pc + 4#64)) := by
                rw [classify_sound hcl, Micro.exec, eSCs hm ha, eSCs hm hb, hm.pcEq]; rfl
              exact ⟨_, _, SafeSteps.step hfetch hord (classify_safe hcl trivial) (SafeSteps.refl _),
                sRCm hm, fun _ _ => by rw [mMP, mMR]⟩
        | load k rd rs off =>
          cases hr : gRC cs rs with
          | none => simp [hr] at hs
          | some vr =>
            simp only [hr, oB] at hs; try dsimp only at hs
            split at hs
            · cases hs
            · rename_i ha_ok
              simp only [bNT, bAF, dEF, bEF, not_or, not_not] at ha_ok
              obtain ⟨⟨ha_lo, ha_hi⟩, ha_mod⟩ := ha_ok; try dsimp only at hs
              cases hmw : cs.mem.get 8 (((vr + off).toNat / 8 * 8 - MB) / 8) with
              | none => simp only [hmw, Option.bind_none] at hs; cases hs
              | some word =>
                simp only [hmw, oB, oS] at hs; subst hs
                set addr := vr + off
                have hreg : g.getReg rs = vr := gRCs hm hr
                have hacc : accessValid addr k.width = true := accessValid_of_nat addr k.width ha_hi ha_mod
                have hsafe : SafeWord addr := Or.inr (by clear * - ha_lo; dsimp [VM_HI, MB, MEM_BASE] at ha_lo ⊢; omega)
                have hal_eq : alignToDword addr = W (MB + 8 * ((addr.toNat / 8 * 8 - MB) / 8)) := by
                  rw [a2D]; congr 1; clear * - ha_lo; dsimp [MB, MEM_BASE] at ha_lo ⊢; omega
                have hidx_lt : (addr.toNat / 8 * 8 - MB) / 8 < MW := by
                  have hkw : 1 ≤ k.width := by cases k <;> decide
                  clear * - ha_lo ha_hi hkw; dsimp [MB, MW, MEM_BASE, MEM_WORDS, MEMORY_BYTES] at ha_lo ha_hi ⊢; omega
                have hread : k.read g addr = k.fromWord word (addr.toNat % 8) := by
                  rw [lRd k g addr ha_mod, hal_eq, hm.memEq _ hidx_lt word hmw]
                have hord : ordinaryStep g instr = some ((g.setReg rd (k.fromWord word (addr.toNat % 8))).setPC (cs.pc + 4#64)) := by
                  rw [classify_sound hcl, Micro.exec, hreg, if_pos hacc, hread, hm.pcEq]; rfl
                exact ⟨_, _, SafeSteps.step hfetch hord (classify_safe hcl (by dsimp only [microSafe]; rw [hreg]; exact hsafe)) (SafeSteps.refl _),
                  sRCm hm, fun _ _ => by rw [mMP, mMR]⟩
        | store k rs1 rs2 off =>
          cases hr1 : gRC cs rs1 with
          | none => simp [hr1] at hs
          | some v1 =>
            cases hr2 : gRC cs rs2 with
            | none => simp [hr1, hr2] at hs
            | some v2 =>
              simp only [hr1, hr2, oB] at hs; try dsimp only at hs
              split at hs
              · cases hs
              · rename_i ha_ok
                simp only [bNT, bAF, dEF, bEF, not_or, not_not] at ha_ok
                obtain ⟨⟨ha_lo, ha_hi⟩, ha_mod⟩ := ha_ok; try dsimp only at hs
                split at hs
                · cases hs
                · rename_i hin
                  simp only [bNT, Bool.eq_false_iff, ne_eq, not_not] at hin
                  set addr := v1 + off
                  have hreg1 : g.getReg rs1 = v1 := gRCs hm hr1
                  have hreg2 : g.getReg rs2 = v2 := gRCs hm hr2
                  have hacc : accessValid addr k.width = true := accessValid_of_nat addr k.width ha_hi ha_mod
                  have hsafe : SafeWord addr := Or.inr (by clear * - ha_lo; dsimp [VM_HI, MB, MEM_BASE] at ha_lo ⊢; omega)
                  set idxM := (addr.toNat / 8 * 8 - MB) / 8
                  have hkw : 1 ≤ k.width := by cases k <;> decide
                  have hidx_lt : idxM < MW := by
                    clear * - ha_lo ha_hi hkw; dsimp [idxM, MB, MW, MEM_BASE, MEM_WORDS, MEMORY_BYTES] at ha_lo ha_hi ⊢; omega
                  have hv_eq : MB + 8 * idxM = addr.toNat / 8 * 8 := by clear * - ha_lo; dsimp [idxM, MB, MEM_BASE] at ha_lo ⊢; omega
                  have hal_eq : alignToDword addr = W (MB + 8 * idxM) := by rw [a2D, hv_eq]
                  have hin' : iR wr (MB + 8 * idxM) = true := by rw [hv_eq]; exact hin
                  cases k with
                  | d =>
                    simp only [oS] at hs; subst hs
                    have hwr : StoreKind.d.write g addr v2 = g.setMem (W (MB + 8 * idxM)) v2 := by
                      rw [sdW g addr v2 ha_mod, hal_eq]
                    have hord : ordinaryStep g instr = some ((g.setMem (W (MB + 8 * idxM)) v2).setPC (cs.pc + 4#64)) := by
                      rw [classify_sound hcl, Micro.exec, hreg1, hreg2, if_pos hacc, hwr, hm.pcEq]; rfl
                    obtain ⟨hm', hf'⟩ := sfM hm hidx_lt hin' (nw := v2)
                    exact ⟨_, _, SafeSteps.step hfetch hord (classify_safe hcl (by dsimp only [microSafe]; rw [hreg1]; exact hsafe)) (SafeSteps.refl _), hm', hf'⟩
                  | w => exact ssS hm hfetch hcl hreg1 hreg2 hacc ha_mod hsafe hidx_lt hal_eq hin' hs
                  | h => exact ssS hm hfetch hcl hreg1 hreg2 hacc ha_mod hsafe hidx_lt hal_eq hin' hs
                  | b => exact ssS hm hfetch hcl hreg1 hreg2 hacc ha_mod hsafe hidx_lt hal_eq hin' hs
        | branch op rs1 rs2 off =>
          cases hr1 : gRC cs rs1 with
          | none => simp [hr1] at hs
          | some v1 =>
            cases hr2 : gRC cs rs2 with
            | none => simp [hr1, hr2] at hs
            | some v2 =>
              simp only [hr1, hr2, oB, oS] at hs; subst hs
              have hord : ordinaryStep g instr = some (g.setPC (if op.eval v1 v2 then cs.pc + off else cs.pc + 4#64)) := by
                rw [classify_sound hcl, Micro.exec, gRCs hm hr1, gRCs hm hr2, hm.pcEq]; rfl
              exact ⟨_, _, SafeSteps.step hfetch hord (classify_safe hcl trivial) (SafeSteps.refl _), ⟨rfl, hm.regsEq, hm.memEq⟩, fun _ _ => rfl⟩
        | jal rd off =>
          try dsimp only at hs; simp only [oS] at hs; subst hs
          have hord : ordinaryStep g instr = some ((g.setReg rd (cs.pc + 4#64)).setPC (cs.pc + off)) := by
            rw [classify_sound hcl, Micro.exec, hm.pcEq]; rfl
          exact ⟨_, _, SafeSteps.step hfetch hord (classify_safe hcl trivial) (SafeSteps.refl _),
            sRCm hm, fun _ _ => by rw [mMP, mMR]⟩
        | jalr rd rs off =>
          cases hr : gRC cs rs with
          | none => simp [hr] at hs
          | some vr =>
            simp only [hr, oB, oS] at hs; subst hs
            have hord : ordinaryStep g instr = some ((g.setReg rd (cs.pc + 4#64)).setPC ((vr + off) &&& ~~~1#64)) := by
              rw [classify_sound hcl, Micro.exec, gRCs hm hr, hm.pcEq]; rfl
            exact ⟨_, _, SafeSteps.step hfetch hord (classify_safe hcl trivial) (SafeSteps.refl _),
              sRCm hm, fun _ _ => by rw [mMP, mMR]⟩
theorem kPow_sound {wr : Rng} :
    ∀ (n : Nat) {cs cs' : CS} {g : MS}, CM cs g → kPow (cStp wr bcT) n cs = some cs' →
      ∃ g' c, SS sGI g n c g' ∧ CM cs' g' ∧ MEO wr g g' := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro cs cs' g hm hr
    cases n with
    | zero => simp only [kPow, oS] at hr; subst hr; exact ⟨g, 0, SafeSteps.refl g, hm, fun _ _ => rfl⟩
    | succ k =>
      unfold kPow at hr
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self o! d!
      split at hr
      · cases h1 : kPow (cStp wr bcT) ((k + 1) / 2) cs with
        | none => simp only [h1] at hr; cases hr
        | some mid =>
          simp only [h1] at hr
          obtain ⟨g1, c1, st1, hm1, hfr1⟩ := ih ((k + 1) / 2) hlt hm h1
          obtain ⟨g2, c2, st2, hm2, hfr2⟩ := ih ((k + 1) / 2) hlt hm1 hr
          exact ⟨g2, c1 + c2, ssE (st1.trans st2) o! rfl, hm2, fun q hq => (hfr2 q hq).trans (hfr1 q hq)⟩
      · cases h1 : kPow (cStp wr bcT) ((k + 1) / 2) cs with
        | none => simp only [h1] at hr; cases hr
        | some mid =>
          simp only [h1] at hr
          cases h2 : kPow (cStp wr bcT) ((k + 1) / 2) mid with
          | none => simp only [h2] at hr; cases hr
          | some mid2 =>
            simp only [h2] at hr
            obtain ⟨g1, c1, st1, hm1, hfr1⟩ := ih ((k + 1) / 2) hlt hm h1
            obtain ⟨g2, c2, st2, hm2, hfr2⟩ := ih ((k + 1) / 2) hlt hm1 h2
            obtain ⟨g3, c3, st3, hm3, hfr3⟩ := cStp_sound hm2 hr
            exact ⟨g3, c1 + c2 + c3, ssE ((st1.trans st2).trans st3) o! rfl, hm3,
              fun q hq => (hfr3 q hq).trans ((hfr2 q hq).trans (hfr1 q hq))⟩
def ldD (idx : Nat) (t : T4 (Option Word)) : LB → T4 (Option Word)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    ldD (idx + 1) (t.set 8 idx (some (b2W [b0, b1, b2, b3, b4, b5, b6, b7]))) rest
  | _ => t
theorem ldD_get :
    ∀ (bs : LB) (idx : Nat) (t : T4 (Option Word)) (j : Nat),
      bs.length % 8 = 0 → idx + bs.length / 8 ≤ 65536 → j < 65536 →
      (ldD idx t bs).get 8 j =
        if idx ≤ j ∧ j < idx + bs.length / 8 then some (b2W ((bs.drop (8 * (j - idx))).take 8)) else t.get 8 j := by
  intro bs; induction bs using WellFounded.induction (measure List.length).wf with
  | h bs ih =>
    intro idx t j h8 hlen hj
    match bs with
    | [] => simp [ldD]
    | [a] | [a,b] | [a,b,c] | [a,b,c,d] | [a,b,c,d,e] | [a,b,c,d,e,f] | [a,b,c,d,e,f,g] => simp at h8
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      simp only [ldD, List.length_cons] at h8 hlen ⊢
      rw [ih rest (by show rest.length < _; simp; omega) (idx + 1) _ j o! o! hj]
      by_cases h1 : idx + 1 ≤ j ∧ j < idx + 1 + rest.length / 8
      · rw [if_pos h1, if_pos o!]
        have hdrop : (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).drop (8 * (j - idx)) = rest.drop (8 * (j - (idx + 1))) := by
          rw [show 8 * (j - idx) = 8 + 8 * (j - (idx + 1)) by omega, ← List.drop_drop]; rfl
        rw [hdrop]
      · rw [if_neg h1, T4.get_set 8 t idx j _ o! hj]
        by_cases h2 : idx = j
        · subst h2; rw [if_pos rfl, if_pos o!]; simp
        · rw [if_neg h2, if_neg o!]
theorem ldD_m {bs : LB} {base : Nat} {t : T4 (Option Word)} {g : MS}
    (hlo : MB ≤ base) (h8 : base % 8 = 0) (hbs8 : bs.length % 8 = 0) (hhi : base + bs.length ≤ MEMORY_BYTES)
    (ht : ∀ j < MW, ∀ w, t.get 8 j = some w → g.getMem (W (MB + 8 * j)) = w) (hd : DA bs base g) :
    ∀ j < MW, ∀ w, (ldD ((base - MB) / 8) t bs).get 8 j = some w → g.getMem (W (MB + 8 * j)) = w := by
  intro j hj w hw
  rw [ldD_get bs ((base - MB) / 8) t j hbs8 (by unfold MB MEM_BASE MEMORY_BYTES at *; omega) (by unfold MW MEM_WORDS at hj; omega)] at hw
  split at hw
  · rename_i h1; simp only [oS] at hw; subst hw
    have hdm := hd (j - (base - MB) / 8) o!
    rw [show base + 8 * (j - (base - MB) / 8) = MB + 8 * j by uMB!; omega] at hdm; exact hdm
  · exact ht j hj w hw
def ldZ (idx : Nat) : Nat → T4 (Option Word) → T4 (Option Word)
  | 0, t => t
  | n + 1, t => ldZ (idx + 1) n (t.set 8 idx (some 0#64))
theorem ldZ_m :
    ∀ (n idx : Nat) (t : T4 (Option Word)) (g : MS), idx + n ≤ MW →
      (∀ j < MW, ∀ w, t.get 8 j = some w → g.getMem (W (MB + 8 * j)) = w) →
      (∀ i < n, g.getMem (W (MB + 8 * (idx + i))) = 0#64) →
      ∀ j < MW, ∀ w, (ldZ idx n t).get 8 j = some w → g.getMem (W (MB + 8 * j)) = w
  | 0, _, t, _, _, ht, _, j, hj, w, hw => ht j hj w hw
  | n + 1, idx, t, g, hlen, ht, hz, j, hj, w, hw => by
    unfold ldZ at hw
    refine ldZ_m n (idx + 1) (t.set 8 idx (some 0#64)) g o! ?_ ?_ j hj w hw
    · intro k hk v hv
      rw [T4.get_set 8 t idx k (some 0#64) (by unfold MW MEM_WORDS at hlen; omega) (by unfold MW MEM_WORDS at hk; omega)] at hv
      by_cases he : idx = k
      · subst he; rw [if_pos rfl, oS] at hv; subst hv; simpa using hz 0 o!
      · rw [if_neg he] at hv; exact ht k hk v hv
    · intro i hi; rw [show idx + 1 + i = idx + (i + 1) by omega]; exact hz (i + 1) o!
def mRA : RW → T4 Word × Nat → T4 Word × Nat
  | [], acc => acc
  | (r, v) :: rest, (t, m) => mRA rest (t.set 3 r.toNat v, m ||| (1 <<< r.toNat))
def mR (rs : RW) : T4 Word × Nat := mRA rs (.leaf 0#64, 0)
def rH (g : MS) : RW → Prop
  | [] => True | (r, v) :: rest => g.getReg r = v ∧ rH g rest
theorem mRAm (g : MS) :
    ∀ (rs : RW) (t : T4 Word) (m : Nat),
      (∀ r : Reg, r ≠ .x0 → hR m r = true → g.getReg r = t.get 3 r.toNat) → rH g rs →
      ∀ r : Reg, r ≠ .x0 → hR (mRA rs (t, m)).2 r = true → g.getReg r = (mRA rs (t, m)).1.get 3 r.toNat
  | [], t, m, ht, _, r, hr, hhas => ht r hr hhas
  | (rd, v) :: rest, t, m, ht, ⟨hrd, hrest⟩, r, hr, hhas => by
    refine mRAm g rest (t.set 3 rd.toNat v) (m ||| (1 <<< rd.toNat)) ?_ hrest r hr hhas
    intro x hx hxh
    rw [T4.get_set 3 t rd.toNat x.toNat v (rLt rd) (rLt x)]
    by_cases he : rd = x
    · subst he; rw [if_pos rfl]; exact hrd
    · rw [if_neg (fun h => he (rEq h))]
      rcases (hRob m rd x).mp hxh with rfl | hold
      · exact absurd rfl he
      · exact ht x hx hold
theorem mRm {g : MS} {rs : RW} (h : rH g rs) :
    ∀ r : Reg, r ≠ .x0 → hR (mR rs).2 r = true → g.getReg r = (mR rs).1.get 3 r.toNat :=
  mRAm g rs (.leaf 0#64) 0 (fun r _ hh => by cases r <;> simp [hR, Reg.toNat] at hh) h
def cR (cs : CS) : RW → Bool
  | [] => true
  | (r, v) :: rest => hR cs.regMask r && (cs.regs.get 3 r.toNat == v) && cR cs rest
theorem cRs {cs : CS} {g : MS} (hm : CM cs g) :
    ∀ rs : RW, (∀ p ∈ rs, p.1 ≠ .x0) → cR cs rs = true → rH g rs
  | [], _, _ => trivial
  | (r, v) :: rest, hnz, hok => by
    simp only [cR, bA, beq_iff_eq] at hok
    exact ⟨(hm.regsEq r (hnz (r, v) s!) hok.1.1).trans hok.1.2,
      cRs hm rest (fun p hp => hnz p (by simp [hp])) hok.2⟩
def rCk (wr : Rng) (n : Nat) (pc0 : Word) (inR : RW)
    (m0 : T4 (Option Word)) (pc1 : Word) (outR : RW) (chk : T4 (Option Word) → Bool) : Bool :=
  let sr := mR inR
  match kPow (cStp wr bcT) n ⟨pc0, sr.1, sr.2, m0⟩ with
  | none => false
  | some cs => (cs.pc == pc1) && cR cs outR && chk cs.mem
theorem rCkS {wr n pc0 inR m0 pc1 outR chk} {g : MS}
    (hok : rCk wr n pc0 inR m0 pc1 outR chk = true) (hpc : g.pc = pc0) (hr : rH g inR)
    (hm : ∀ j < MW, ∀ w, m0.get 8 j = some w → g.getMem (W (MB + 8 * j)) = w)
    (hnz : ∀ p ∈ outR, p.1 ≠ .x0) :
    ∃ g' c cs, SS sGI g n c g' ∧ CM cs g' ∧
      g'.pc = pc1 ∧ rH g' outR ∧ chk cs.mem = true ∧ MEO wr g g' := by
  unfold rCk at hok; dsimp only at hok
  cases hrun : kPow (cStp wr bcT) n ⟨pc0, (mR inR).1, (mR inR).2, m0⟩ with
  | none => simp only [hrun] at hok; cases hok
  | some cs =>
    simp only [hrun, bA, beq_iff_eq] at hok
    obtain ⟨g', c, hst, hcm, hfr⟩ := kPow_sound n ⟨hpc, mRm hr, hm⟩ hrun
    exact ⟨g', c, cs, hst, hcm, hcm.pcEq.trans hok.1.1, cRs hcm outR hnz hok.1.2, hok.2, hfr⟩
def ckD (t : T4 (Option Word)) (idx : Nat) : LB → Bool
  | [] => true
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    (t.get 8 idx == some (b2W [b0, b1, b2, b3, b4, b5, b6, b7])) && ckD t (idx + 1) rest
  | _ => false
theorem ckD_get (t : T4 (Option Word)) :
    ∀ (bs : LB) (idx : Nat), ckD t idx bs = true →
      ∀ i, 8 * i < bs.length → t.get 8 (idx + i) = some (b2W ((bs.drop (8 * i)).take 8)) := by
  intro bs; induction bs using WellFounded.induction (measure List.length).wf with
  | h bs ih =>
    intro idx hok i hi
    match bs with
    | [] => simp at hi
    | [a] | [a,b] | [a,b,c] | [a,b,c,d] | [a,b,c,d,e] | [a,b,c,d,e,f] | [a,b,c,d,e,f,g] => simp [ckD] at hok
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      simp only [ckD, bA, beq_iff_eq] at hok
      cases i with
      | zero => simpa using hok.1
      | succ k =>
        have hrec := ih rest (by show rest.length < _; simp; omega) (idx + 1) hok.2 k (by simp at hi; omega)
        rw [show idx + (k + 1) = idx + 1 + k by omega]; exact hrec
theorem da_ckD {cs : CS} {g : MS} (hm : CM cs g) {base : Nat} {bs : LB}
    (hlo : MB ≤ base) (h8 : base % 8 = 0) (hhi : base + bs.length ≤ MEMORY_BYTES)
    (hok : ckD cs.mem ((base - MB) / 8) bs = true) : DA bs base g := fun i hi => by
  have hmem := hm.memEq ((base - MB) / 8 + i) (by uMW!; omega) _
    (ckD_get cs.mem bs ((base - MB) / 8) hok i hi)
  rw [show MB + 8 * ((base - MB) / 8 + i) = base + 8 * i by uMB!; omega] at hmem; exact hmem
theorem slice_eq_dt (bs : LB) {wOff wLen i : Nat} (hi : i < wLen) :
    (((bs.drop (8 * wOff)).take (8 * wLen)).drop (8 * i)).take 8 = (bs.drop (8 * (wOff + i))).take 8 := by
  rw [List.drop_take, List.drop_drop, List.take_take, show min 8 (8 * wLen - 8 * i) = 8 by omega,
    show 8 * wOff + 8 * i = 8 * (wOff + i) by omega]
theorem sl_ckD {cs : CS} {g : MS} (hm : CM cs g) {base wOff wLen : Nat} {bs : LB}
    (hlo : MB ≤ base) (h8 : base % 8 = 0) (hbs : 8 * (wOff + wLen) ≤ bs.length) (hhi : base + 8 * (wOff + wLen) ≤ MEMORY_BYTES)
    (hok : ckD cs.mem ((base + 8 * wOff - MB) / 8) ((bs.drop (8 * wOff)).take (8 * wLen)) = true) :
    ∀ i < wLen, g.getMem (W (base + 8 * (wOff + i))) = b2W ((bs.drop (8 * (wOff + i))).take 8) := fun i hi => by
  have hlen : ((bs.drop (8 * wOff)).take (8 * wLen)).length = 8 * wLen := by simp; omega
  have hmem := hm.memEq _ (by uMW!; omega) _
    (ckD_get cs.mem _ ((base + 8 * wOff - MB) / 8) hok i (by rw [hlen]; omega))
  rw [show MB + 8 * ((base + 8 * wOff - MB) / 8 + i) = base + 8 * (wOff + i) by uMB!; omega,
      slice_eq_dt bs hi] at hmem; exact hmem
theorem da_sl {bs : LB} {base wOff wLen : Nat} {g : MS}
    (hd : DA bs base g) (hbs : 8 * (wOff + wLen) ≤ bs.length) :
    DA ((bs.drop (8 * wOff)).take (8 * wLen)) (base + 8 * wOff) g := fun i hi => by
  have hlen : ((bs.drop (8 * wOff)).take (8 * wLen)).length = 8 * wLen := by simp; omega
  rw [hlen] at hi; rw [slice_eq_dt bs o!, show base + 8 * wOff + 8 * i = base + 8 * (wOff + i) by omega]
  exact hd (wOff + i) o!
def ckN (t : T4 (Option Word)) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | idx, count + 1, m => (t.get 8 idx == some (W m)) && ckN t (idx + 1) count (m >>> 64)
theorem ckN_get (t : T4 (Option Word)) :
    ∀ (count idx m : Nat), ckN t idx count m = true →
      ∀ i < count, t.get 8 (idx + i) = some (W (m >>> (64 * i))) := by
  intro count; induction count with
  | zero => intro _ _ _ i hi; omega
  | succ c ih =>
    intro idx m hok i hi; simp only [ckN, bA, beq_iff_eq] at hok
    cases i with
    | zero => simpa using hok.1
    | succ k =>
      rw [show idx + (k + 1) = idx + 1 + k by omega, ih (idx + 1) (m >>> 64) hok.2 k o!,
        ← Nat.shiftRight_add, show 64 + 64 * k = 64 * (k + 1) by omega]
theorem nw_ckN {cs : CS} {g : MS} (hm : CM cs g) {base wOff count M : Nat}
    (hlo : MB ≤ base) (h8 : base % 8 = 0) (hhi : base + 8 * (wOff + count) ≤ MEMORY_BYTES)
    (hok : ckN cs.mem ((base + 8 * wOff - MB) / 8) count (M >>> (64 * wOff)) = true) :
    ∀ i < count, g.getMem (W (base + 8 * (wOff + i))) = W (M >>> (64 * (wOff + i))) := fun i hi => by
  have hmem := hm.memEq _ (by uMW!; omega) _
    (ckN_get cs.mem count ((base + 8 * wOff - MB) / 8) (M >>> (64 * wOff)) hok i hi)
  rw [show MB + 8 * ((base + 8 * wOff - MB) / 8 + i) = base + 8 * (wOff + i) by uMB!; omega,
      ← Nat.shiftRight_add, show 64 * wOff + 64 * i = 64 * (wOff + i) by omega] at hmem; exact hmem
theorem extractByte_ofNat_shr (M i j : Nat) (hj : j < 8) :
    extractByte (W (M >>> (64 * i))) j = BitVec.ofNat 8 (Lz.byteOf M (8 * i + j)) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [extractByte_getLsbD, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp only [hb, show j * 8 + b < 64 by omega, decide_true, Bool.true_and, Nat.testBit_shiftRight, Lz.testBit_byteOf]
  congr 1; omega
theorem da_nw {g : MS} {base count M : Nat} {target : LB}
    (h8 : base % 8 = 0) (hhi : base + 8 * count ≤ MEMORY_BYTES)
    (hlen : target.length = 8 * count) (hmatch : Lz.bytesMatch target M 0 = true)
    (hw : ∀ i < count, g.getMem (W (base + 8 * i)) = W (M >>> (64 * i))) : DA target base g := by
  have hba : Lz.BytesAt g base (8 * count) M := fun k hk => by
    rw [Lz.getByte_of_word g h8 k (by unfold MEMORY_BYTES at hhi; omega), hw (k / 8) o!,
      extractByte_ofNat_shr M (k / 8) (k % 8) o!, show 8 * (k / 8) + k % 8 = k by omega]
  exact hba.dataAt h8 o! (by unfold MEMORY_BYTES at hhi; omega) hlen hmatch
def ckRtE (t : T4 (Option Word)) (f : Fin 4) : Nat → Bool
  | 0 => true
  | j + 1 => (t.get 8 ((0xfd4000 + 320 * f.val + 8 * j - MB) / 8) == some (routeSlotWord f j)) && ckRtE t f j
def ckRt (t : T4 (Option Word)) : Bool := ckRtE t 0 36 && ckRtE t 1 36 && ckRtE t 2 36 && ckRtE t 3 36
theorem ckRtE_get (t : T4 (Option Word)) (f : Fin 4) :
    ∀ n, ckRtE t f n = true → ∀ j < n, t.get 8 ((0xfd4000 + 320 * f.val + 8 * j - MB) / 8) = some (routeSlotWord f j)
  | 0, _, _, hj => by omega
  | n + 1, hok, j, hj => by
    simp only [ckRtE, bA, beq_iff_eq] at hok
    by_cases he : j = n
    · subst he; exact hok.1
    · exact ckRtE_get t f n hok.2 j o!
theorem rt_ckRt {cs : CS} {g : MS} (hm : CM cs g) (hok : ckRt cs.mem = true) :
    ∀ (f : Fin 4) (j : Nat), j < 36 → g.getMem (W (0xfd4000 + 320 * f.val + 8 * j)) = routeSlotWord f j := by
  simp only [ckRt, bA] at hok; obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
  have one : ∀ (f : Fin 4), ckRtE cs.mem f 36 = true →
      ∀ j < 36, g.getMem (W (0xfd4000 + 320 * f.val + 8 * j)) = routeSlotWord f j := fun f hf j hj => by
    have hmem := hm.memEq _ (by have := f.isLt; unfold MB MW MEM_BASE MEM_WORDS; omega) _ (ckRtE_get cs.mem f 36 hf j hj)
    rw [show MB + 8 * ((0xfd4000 + 320 * f.val + 8 * j - MB) / 8) = 0xfd4000 + 320 * f.val + 8 * j by unfold MB MEM_BASE; omega] at hmem; exact hmem
  intro f; fin_cases f
  · exact one 0 h0
  · exact one 1 h1
  · exact one 2 h2
  · exact one 3 h3
def rbM : T4 (Option Word) := ldD ((0xfd8000 - MB) / 8) (.leaf none) rBL
theorem rbM_m {g : MS} (h : DA rBD 0xfd8000 g) :
    ∀ j < MW, ∀ w, rbM.get 8 j = some w → g.getMem (W (MB + 8 * j)) = w := by
  have hlen : rBL.length = 928 := by rw [← rBE, rawBootData_len]
  exact ldD_m d! d! (by rw [hlen]) (by rw [hlen]; decide) (fun _ _ _ hw => by cases hw) (rBE ▸ h)
theorem mAdj {lo mid hi : Nat} {a b c : MS} (h12 : lo ≤ mid) (h23 : mid ≤ hi)
    (h1 : MEO [(lo, mid)] a b) (h2 : MEO [(mid, hi)] b c) : MEO [(lo, hi)] a c := fun q hq =>
  (h2 q fun r hr => by simp at hr; subst hr; have := hq (lo, hi) s!; omega).trans
    (h1 q fun r hr => by simp at hr; subst hr; have := hq (lo, hi) s!; omega)
theorem mTr {rs₁ rs₂ : Rng} {a b c : MS}
    (h1 : MEO rs₁ a b) (h2 : MEO rs₂ b c) : MEO (rs₁ ++ rs₂) a c := fun q hq =>
  (h2 q fun r hr => hq r (List.mem_append_right _ hr)).trans (h1 q fun r hr => hq r (List.mem_append_left _ hr))
theorem mPt {rs : Rng} {a b : MS} (h : MEO rs a b) {addr : Nat} (hlt : addr < 2 ^ 64)
    (hout : ∀ r ∈ rs, addr < r.1 ∨ r.2 ≤ addr) : b.getMem (W addr) = a.getMem (W addr) :=
  h (W addr) (by rw [bvN hlt]; exact hout)
theorem kdO {rs : Rng} {bs : LB} {base : Nat} {a b : MS}
    (hd : DA bs base a) (hm : MEO rs a b) (hhi : base + bs.length ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ rs, base + bs.length ≤ r.1 ∨ r.2 ≤ base) : DA bs base b := fun i hi => by
  rw [mPt hm (by unfold MEMORY_BYTES at hhi; omega) (fun r hr => by
    rcases hdisj r hr with h1 | h2
    · exact Or.inl o!
    · exact Or.inr o!)]
  exact hd i hi
def cZ (base wOff wLen n : Nat) (pc0 pc1 : Word) (inR outR : RW) (bs : LB) : Bool :=
  rCk [(base + 8 * wOff, base + 8 * (wOff + wLen))] n pc0 inR
    (ldZ ((base + 8 * wOff - MB) / 8) wLen rbM) pc1 outR
    (fun m => ckD m ((base + 8 * wOff - MB) / 8) ((bs.drop (8 * wOff)).take (8 * wLen)))
def cD (wOff wLen n : Nat) (pc0 pc1 : Word) (inR outR : RW) : Bool :=
  rCk [(0xffcf70 + 8 * wOff, 0xffcf70 + 8 * (wOff + wLen))] n pc0 inR
    (ldD ((0xffcf70 + 8 * wOff - MB) / 8) rbM
      ((vmSignData.drop (8 * ((0xffcf70 + 8 * wOff - VM_DATA_BASE) / 8))).take (8 * wLen))) pc1 outR
    (fun m => ckD m ((0xffcf70 + 8 * wOff - MB) / 8) ((DpBoot.fixedTail.drop (8 * wOff)).take (8 * wLen)))
theorem sZS {base zLo zHi wOff wLen n : Nat} {pc0 pc1 : Word} {inR outR : RW} {bs : LB} {g0 g : MS}
    (hok : cZ base wOff wLen n pc0 pc1 inR outR bs = true)
    (hlo : MB ≤ base) (h8 : base % 8 = 0) (hbs : 8 * (wOff + wLen) ≤ bs.length) (hhi : base + 8 * (wOff + wLen) ≤ MEMORY_BYTES)
    (hz1 : zLo ≤ base + 8 * wOff) (hz2 : base + 8 * (wOff + wLen) ≤ zHi) (hfr0 : MEO [(zLo, base + 8 * wOff)] g0 g)
    (hraw : DA rBD 0xfd8000 g0) (hraw_d : 0xfd83a0 ≤ zLo)
    (hz : ∀ a : Word, zLo ≤ a.toNat → a.toNat < zHi → g0.getMem a = 0#64)
    (hpc : g.pc = pc0) (hr : rH g inR) (hnz : ∀ p ∈ outR, p.1 ≠ .x0) :
    ∃ g' c, SS sGI g n c g' ∧ g'.pc = pc1 ∧ rH g' outR ∧
      (∀ i < wLen, g'.getMem (W (base + 8 * (wOff + i))) = b2W ((bs.drop (8 * (wOff + i))).take 8)) ∧
      MEO [(base + 8 * wOff, base + 8 * (wOff + wLen))] g g' ∧ MEO [(zLo, base + 8 * (wOff + wLen))] g0 g' := by
  have hraw' : DA rBD 0xfd8000 g :=
    kdO hraw hfr0 (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp; omega)
  have hm := ldZ_m wLen ((base + 8 * wOff - MB) / 8) rbM g (by uMW!; omega)
    (rbM_m hraw') (fun i hi => by
      have ha : MB + 8 * ((base + 8 * wOff - MB) / 8 + i) = base + 8 * (wOff + i) := by uMB!; omega
      rw [ha, mPt hfr0 (by unfold MEMORY_BYTES at hhi; omega) s!]
      exact hz _ (by rw [bvN (by unfold MEMORY_BYTES at hhi; omega)]; omega)
                 (by rw [bvN (by unfold MEMORY_BYTES at hhi; omega)]; omega))
  obtain ⟨g', c, cs, hst, hcm, hpc', hrh', hck, hfr⟩ := rCkS hok hpc hr hm hnz
  exact ⟨g', c, hst, hpc', hrh', sl_ckD hcm hlo h8 hbs hhi hck, hfr, mAdj hz1 o! hfr0 hfr⟩
theorem sDS {wOff wLen n : Nat} {pc0 pc1 : Word} {inR outR : RW} {g0 g : MS}
    (hok : cD wOff wLen n pc0 pc1 inR outR = true) (hloD : VM_DATA_BASE ≤ 0xffcf70 + 8 * wOff) (hhiD : 0xffcf70 + 8 * (wOff + wLen) ≤ MEMORY_BYTES)
    (hfr0 : MEO [(0xffcf80, 0xffcf70 + 8 * wOff)] g0 g) (hraw : DA rBD 0xfd8000 g0) (hdisk : DA vmSignData VM_DATA_BASE g0)
    (hpc : g.pc = pc0) (hr : rH g inR) (hnz : ∀ p ∈ outR, p.1 ≠ .x0) :
    ∃ g' c, SS sGI g n c g' ∧ g'.pc = pc1 ∧ rH g' outR ∧
      (∀ i < wLen, g'.getMem (W (0xffcf70 + 8 * (wOff + i))) = b2W ((DpBoot.fixedTail.drop (8 * (wOff + i))).take 8)) ∧
      MEO [(0xffcf70 + 8 * wOff, 0xffcf70 + 8 * (wOff + wLen))] g g' ∧ MEO [(0xffcf80, 0xffcf70 + 8 * (wOff + wLen))] g0 g' := by
  have hraw' : DA rBD 0xfd8000 g :=
    kdO hraw hfr0 (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp)
  set dOff := (0xffcf70 + 8 * wOff - VM_DATA_BASE) / 8
  have hbase_eq : VM_DATA_BASE + 8 * dOff = 0xffcf70 + 8 * wOff := by dsimp [dOff, VM_DATA_BASE] at hloD ⊢; omega
  have hd_len : 8 * (dOff + wLen) ≤ vmSignData.length := by rw [vmSignData_len]; dsimp [dOff, VM_DATA_BASE, MEMORY_BYTES] at hloD hhiD ⊢; omega
  have hsl_len : ((vmSignData.drop (8 * dOff)).take (8 * wLen)).length = 8 * wLen := by simp; omega
  have hdk : DA ((vmSignData.drop (8 * dOff)).take (8 * wLen)) (0xffcf70 + 8 * wOff) g := by
    have h1 := da_sl hdisk hd_len; rw [hbase_eq] at h1
    exact kdO h1 hfr0 (by rw [hsl_len]; omega) (by rw [hsl_len]; simp)
  have hm := ldD_m (base := 0xffcf70 + 8 * wOff) (by unfold MB MEM_BASE; omega) o!
    (by rw [hsl_len]; omega) (by rw [hsl_len]; omega) (rbM_m hraw') hdk
  obtain ⟨g', c, cs, hst, hcm, hpc', hrh', hck, hfr⟩ := rCkS hok hpc hr hm hnz
  exact ⟨g', c, hst, hpc', hrh',
    sl_ckD hcm d! d! (by rw [DpBoot.tail_len]; unfold MEMORY_BYTES at hhiD; omega) hhiD hck,
    hfr, mAdj (by unfold VM_DATA_BASE at hloD; omega) o! hfr0 hfr⟩
theorem pickFt {g g9 : MS} {wOff wLen tHi i : Nat}
    (hs : ∀ k < wLen, g.getMem (W (0xffcf70 + 8 * (wOff + k))) = b2W ((DpBoot.fixedTail.drop (8 * (wOff + k))).take 8))
    (hfr : MEO [(0xffcf70 + 8 * (wOff + wLen), tHi)] g g9)
    (h1 : wOff - 2 ≤ i) (h2 : i < wOff - 2 + wLen) (h3 : 2 ≤ wOff) (h4 : 0xffcf80 + 8 * i < 2 ^ 64) :
    g9.getMem (W (0xffcf80 + 8 * i)) = b2W ((DpBoot.fixedTail.drop (16 + 8 * i)).take 8) := by
  rw [mPt hfr h4 so!]
  have h := hs (i - (wOff - 2)) o!
  rw [show 0xffcf70 + 8 * (wOff + (i - (wOff - 2))) = 0xffcf80 + 8 * i by omega,
      show 8 * (wOff + (i - (wOff - 2))) = 16 + 8 * i by omega] at h; exact h
structure VmAndRoute (s : MS) : Prop where
  vm : SignVm.VmState s
  route : RouteTabAt s
theorem VmAndRoute.of_mem_eq {s t : MS} (hm : ∀ a, t.getMem a = s.getMem a) (h : VmAndRoute s) : VmAndRoute t :=
  ⟨h.vm.of_mem_eq hm, fun f => ⟨fun j hj => (hm _).trans ((h.route f).1 j hj), (hm _).trans (h.route f).2⟩⟩
theorem VmAndRoute.of_mem_ge {s t : MS} (hm : ∀ a : Word, 0xfa0000 ≤ a.toNat → t.getMem a = s.getMem a)
    (h : VmAndRoute s) : VmAndRoute t :=
  ⟨h.vm.of_mem_ge hm, fun f =>
    ⟨fun j hj => (hm _ (by have := f.isLt; rw [bvN o!]; omega)).trans ((h.route f).1 j hj),
     (hm _ (by have := f.isLt; rw [bvN o!]; omega)).trans (h.route f).2⟩⟩
namespace DpSym
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.SignVm
open ShrincsGolfCandidate.S2769.Machine.BootPack
  (copyWordsCode HalfRow chainSpan chainStart dpRow27Step dpRow27Sum dpRow27Cost)
open NttBoot Survive WDp
open DpBoot (read_away split_data keep_data data_words)
abbrev HR := HalfRow
abbrev sRun := @symRun_safe_reloc
abbrev cSub := @CodeAt.sub
abbrev sMem := @SymState.memEq_of_nil
abbrev sReg := @SymState.regsPreserved
abbrev fAt := @CodeAt.fetch_at
abbrev kD := @keep_data
abbrev rPc0 := @bv_reloc_pc0
theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl
theorem mem24_vm : VM_HI = 0xfd4000 := rfl
theorem W_add (a b : Nat) : W a + W b = W (a + b) := (BitVec.ofNat_add a b).symm
theorem W_sub {a b : Nat} (h : b ≤ a) : W a - W b = W (a - b) := by
  apply BitVec.eq_of_toNat_eq; dsimp only [W]; rw [BitVec.toNat_sub]
  have e : a = (a - b) + b := by omega
  conv_lhs => rw [e]
  simp only [BitVec.toNat_ofNat]; omega
theorem W_sub1 {a : Nat} (ha1 : 1 ≤ a) (ha : a < 2 ^ 64) :
    W a + 18446744073709551615#64 = W (a - 1) := by
  rw [show (18446744073709551615#64 : Word) = W (2 ^ 64 - 1) from by decide]
  exact Lz.W_add_neg ha1 ha d!
theorem W_bne_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a != W b) = decide (a ≠ b) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq]
  exact not_congr ⟨Lz.W_inj ha hb, fun h => h ▸ rfl⟩
theorem W_shl3 {n : Nat} (hn : 8 * n < 2 ^ 64) :
    W n <<< ((3#64 : Word).toNat % 64) = W (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  change (W n <<< 3).toNat = (W (8 * n)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt o!, Nat.mod_eq_of_lt o!, Nat.mod_eq_of_lt o!]; ring
theorem W_shl1 {n : Nat} (hn : 2 * n < 2 ^ 64) :
    W n <<< ((1#64 : Word).toNat % 64) = W (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  change (W n <<< 1).toNat = (W (2 * n)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt o!, Nat.mod_eq_of_lt o!, Nat.mod_eq_of_lt o!]; ring
theorem W_shr1 {n : Nat} (hn : n < 2 ^ 64) :
    W n >>> ((1#64 : Word).toNat % 64) = W (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  change (W n >>> 1).toNat = (W (n / 2)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt o!]
theorem W_slt_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (W a).slt (W b) = decide (a < b) := by
  dsimp only [W]
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    bvN o!, bvN o!,
    if_pos o!, if_pos o!]
  simp only [Int.ofNat_lt]
theorem W_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a).ult (W b) = decide (a < b) := WDp.ofNat_ult ha hb
theorem rel_pc (base : Word) (off1 off2 : Nat) :
    W (0x1000 + 4 * off2) + ((base + W (4 * off1)) - 0x1000#64) = base + W (4 * (off1 + off2)) := by
  have h1 : W (0x1000 + 4 * off2) = 0x1000#64 + W (4 * off2) := by rw [W_add]
  rw [h1]; simp only [W, BitVec.ofNat_add, Nat.mul_add]; bv_omega
theorem safeWordVM {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES)
    (hlo : VM_HI ≤ a) : safeAccessValid (W a) 8 = true :=
  safeAccessValid_of_align8 h8 hhi (Or.inr hlo)
theorem sjS {im : Image} {s : MS} {rd : Reg} {off : BitVec 21}
    (hf : fetch im s = some (.base (.JAL rd off))) :
    SS im s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + sE21 off)) :=
  SafeSteps.of_jal hf
theorem step_jalr0_safe {im : Image} {s : MS} {rs : Reg}
    (hf : fetch im s = some (.base (.JALR .x0 rs 0#12))) :
    SS im s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) = some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)
theorem mem_trans_single {s u t : MS} {a b c : Nat}
    (h1 : MEO [(a, b)] s u) (h2 : MEO [(b, c)] u t)
    (hab : a ≤ b) (hbc : b ≤ c) : MEO [(a, c)] s t :=
  RankBoot.Tail.merge h1 h2 hab hbc
abbrev mTS := @mem_trans_single
theorem mem_trans_two {s u t : MS} {a1 b1 a2 b2 : Nat}
    (h1 : MEO [(a1, b1)] s u) (h2 : MEO [(a2, b2)] u t) :
    MEO [(a1, b1), (a2, b2)] s t := fun q hq =>
  (h2 q (fun r hr => hq r (by simp [List.mem_cons] at hr ⊢; exact Or.inr hr))).trans
    (h1 q (fun r hr => hq r (by simp [List.mem_cons] at hr ⊢; exact Or.inl hr)))
theorem jal_getReg_ne {s : MS} {rd r : Reg} {a b : Word} (h : r ≠ rd) :
    ((s.setReg rd a).setPC b).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h.symm]
theorem jal_getReg_eq {s : MS} {rd : Reg} {a b : Word} (h : rd ≠ .x0) :
    ((s.setReg rd a).setPC b).getReg rd = a := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq h]
theorem jal_getMem {s : MS} {rd : Reg} {a b q : Word} :
    ((s.setReg rd a).setPC b).getMem q = s.getMem q := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
theorem RegsPreserved.mono {xs ys : List Reg} {s t : MS}
    (h : RP xs s t) (hsub : xs.all (fun r => decide (r ∈ ys)) = true) :
    RP ys s t := fun r hr =>
  h r (fun hx => hr (of_decide_eq_true (List.all_eq_true.mp hsub r hx)))
theorem bv_and_not1_of_mod4 {a : Word} (h4 : a.toNat % 4 = 0) : a &&& ~~~1#64 = a := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
  have hn : (~~~(1#64 : Word)).toNat = 2 ^ 64 - 2 := by decide
  rw [hn]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  cases i with
  | zero =>
    have h0 : a.toNat.testBit 0 = false := by rw [Nat.testBit_zero]; simp; omega
    rw [h0, Bool.false_and]
  | succ k =>
    by_cases hk : k + 1 < 64
    · have h1 : ∀ k < 63, (2 ^ 64 - 2 : Nat).testBit (k + 1) = true := by decide
      rw [h1 k o!, Bool.and_true]
    · have ha : a.toNat < 2 ^ (k + 1) :=
        lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right d! o!)
      rw [Nat.testBit_lt_two_pow ha, Bool.false_and]
theorem dp_step_add {w p k x : Nat} (hx : x + 1 < widthAt w p k) :
    W (WDp.count w p (k + 1) x) + W (WDp.count w p k (x + 1)) = W (WDp.count w p (k + 1) (x + 1)) := by
  have h := WDp.count_step w p k x; rw [dc, if_neg o!, Nat.add_zero] at h; rw [W_add, ← h]
theorem dp_step_sub {w p k x : Nat} (hx : widthAt w p k ≤ x + 1) :
    W (WDp.count w p (k + 1) x) + W (WDp.count w p k (x + 1)) - W (WDp.count w p k (x + 1 - widthAt w p k)) =
      W (WDp.count w p (k + 1) (x + 1)) := by
  have h := WDp.count_step w p k x; rw [dc, if_pos hx] at h
  rw [W_add, ← h]; dsimp only [W]; rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
theorem count_r0 (w p : Nat) : WDp.count w p 0 0 = 1 := by simp [WDp.count, cntCut, S2795.cntW]
theorem count_r1 {w p x : Nat} (hw : 1 < w) (hx : x < widthAt w p 0) : WDp.count w p 1 x = 1 := by
  induction x with
  | zero => rw [WDp.count_zero w p 0 hw, count_r0]
  | succ x ih =>
    have h := WDp.count_step w p 0 x
    rw [dc, if_neg o!, Nat.add_zero, WDp.count_outside hw p 0 (x + 1) (by simp [dpDegree]), Nat.add_zero] at h
    rw [h, ih o!]
theorem count_r2 {w p x : Nat} (hw : 1 < w) (h01 : widthAt w p 0 = widthAt w p 1)
    (hx : x < widthAt w p 1) : WDp.count w p 2 x = x + 1 := by
  induction x with
  | zero => rw [WDp.count_zero w p 1 hw, count_r1 hw o!]
  | succ x ih =>
    have h := WDp.count_step w p 1 x
    rw [dc, if_neg o!, Nat.add_zero, count_r1 hw o!] at h
    rw [h, ih o!]
theorem cSp2 (W0 n : Nat) (hn : 2 ≤ n) : chainSpan W0 n = (n * (W0 - 1)) / 2 + 1 := by
  match n with | 0 | 1 => omega | k + 2 => rfl
theorem cStS (W0 a b : Nat) :
    chainStart W0 ((a + 1) + b) = chainStart W0 (a + b) + chainSpan W0 (a + b) := by
  rw [show (a + 1) + b = (a + b) + 1 by omega]; rfl
theorem dpRow27Sum_eq (W0 L : Nat) :
    ∀ S, dpRow27Sum W0 L S = 11 * S + (S - L) + 6 * (S - W0) + (S - (W0 + L))
  | 0 => by simp [dpRow27Sum]
  | n + 1 => by rw [dpRow27Sum, dpRow27Sum_eq W0 L n, dpRow27Step]; split_ifs <;> omega
abbrev cpHC : L32 := copyWordsCode.take 2
abbrev cpLC : L32 := (copyWordsCode.drop 2).take 5
shrincs_block cpH := symRun {} cpHC 0x1000#64 2
shrincs_block cpL := symRun {} cpLC 0x1000#64 5
def cpCl : List Reg := [.x5, .x6, .x10, .x11]
theorem copy_loop_safe {im : Image} {pc : Word} (hc : CodeAt im (pc + W 8) cpLC) :
    ∀ (n src dst : Nat) (s : MS), 1 ≤ n →
      s.pc = pc + W 8 →
      s.getReg .x10 = W src → s.getReg .x11 = W dst → s.getReg .x5 = W (dst + 8 * n) →
      src % 8 = 0 → dst % 8 = 0 → VM_HI ≤ src → VM_HI ≤ dst →
      src + 8 * n ≤ MEMORY_BYTES → dst + 8 * n ≤ MEMORY_BYTES →
      (src + 8 * n ≤ dst ∨ dst + 8 * n ≤ src) →
      ∃ t, SS im s (5 * n) (5 * n) t ∧ t.pc = pc + W 28 ∧
        RP cpCl s t ∧
        t.getReg .x10 = W (src + 8 * n) ∧ t.getReg .x11 = W (dst + 8 * n) ∧
        (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) ∧
        MEO [(dst, dst + 8 * n)] s t := by
  have hm := mem24
  intro n; induction n with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro src dst s _ hpc h10 h11 h5 hs8 hd8 hsvm hdvm hsz hdz hsep
    let p := cpL.res.pc.eval s + ((pc + W 8) - 0x1000#64)
    let u := cpL.res.st.toState s p
    have hrun : SS im s 5 5 u := sRun cpL rfl hc s hpc (by
      simp only [obligsSafe, cpL.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
        h10, h11, BitVec.add_zero, W]
      exact ⟨safeWordVM hd8 o! hdvm, safeWordVM hs8 o! hsvm⟩)
    have hu10 : u.getReg .x10 = W (src + 8) := by
      simp only [u, SymState.toState_getReg, cpL.res, RegFile.get, E.eval, BinOp.eval, h10]; exact W_add src 8
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, cpL.res, RegFile.get, E.eval, BinOp.eval, h11]; exact W_add dst 8
    have hu_pres : RP cpCl s u := sReg rfl s p
    have hu5' : u.getReg .x5 = W (dst + 8 * (k + 1)) := by
      simp only [u, SymState.toState_getReg, cpL.res, RegFile.get, E.eval, h5]
    have huw : u.getMem (W dst) = s.getMem (W src) := by
      simp only [u, SymState.toState_getMem, cpL.res, memEval, Addr.eval, E.eval,
        h10, h11, BitVec.add_zero, if_true]
    have humem : MEO [(dst, dst + 8)] s u := by
      apply region s p .x11 h11 (len := 8) o!
      intro kv hk; simp only [cpL.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if k = 0 then pc + W 28 else pc + W 8 := by
      dsimp only [u, SymState.toState_pc, p]
      simp only [cpL.res, E.eval, BinOp.eval, CmpOp.eval, h11, h5, W_add dst 8]
      rw [W_bne_iff o! o!]
      by_cases hk0 : k = 0
      · rw [decide_eq_false o!, if_neg d!, if_pos hk0]
        simpa only [show 4 * (2 + 5) = 28 from rfl] using rel_pc pc 2 5
      · rw [decide_eq_true o!, if_pos rfl, if_neg hk0]
        simpa only [show 4 * (2 + 0) = 8 from rfl] using rel_pc pc 2 0
    cases k with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu10, hu11, ?_, humem⟩
      intro i hi; obtain rfl : i = 0 := by omega
      simpa using huw
    | succ k' =>
      rw [if_neg (Nat.succ_ne_zero k')] at hupc
      have hu5'' : u.getReg .x5 = W (dst + 8 + 8 * (k' + 1)) := by rw [hu5']; congr 1; omega
      obtain ⟨t, ht, htpc, htpres, ht10, ht11, htw, htmem⟩ :=
        ih (src + 8) (dst + 8) u o! hupc hu10 hu11 hu5''
          o! o! o! o! o! o! o!
      refine ⟨t, ssE (hrun.trans ht) o! o!, htpc,
        hu_pres.trans htpres ih! ih!,
        by rw [ht10]; congr 1; omega, by rw [ht11]; congr 1; omega, ?_,
        mTS humem (by simpa only [show dst + 8 + 8 * (k' + 1) = dst + 8 * (k' + 1 + 1) by omega] using htmem) o! o!⟩
      intro i hi; cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact (read_away htmem o! (.inl o!)).trans huw
      | succ j =>
        have h1 := htw j o!
        rw [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega, show src + 8 + 8 * j = src + 8 * (j + 1) by omega] at h1
        exact h1.trans (read_away humem o! (by rcases hsep with h | h <;> [left; right] <;> omega))
theorem cwRun {im : Image} {pc : Word} (hc : CodeAt im pc copyWordsCode)
    {s : MS} {src dst n : Nat}
    (hp : s.pc = pc) (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst)
    (h12 : s.getReg .x12 = W n) (hn : 1 ≤ n)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsz : src + 8 * n ≤ MEMORY_BYTES) (hdz : dst + 8 * n ≤ MEMORY_BYTES)
    (hsep : src + 8 * n ≤ dst ∨ dst + 8 * n ≤ src)
    (hsvm : VM_HI ≤ src := by decide) (hdvm : VM_HI ≤ dst := by decide) :
    ∃ t, SS im s (3 + 5 * n) (3 + 5 * n) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RP cpCl s t ∧
      t.getReg .x10 = W (src + 8 * n) ∧ t.getReg .x11 = W (dst + 8 * n) ∧
      (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) ∧
      MEO [(dst, dst + 8 * n)] s t := by
  have hm := mem24
  have hcH : CodeAt im pc cpHC := by simpa [cpHC] using cSub hc 0 2 d!
  have hcL : CodeAt im (pc + W 8) cpLC := cSub hc 2 5 d!
  let p1 := cpH.res.pc.eval s + (pc - 0x1000#64)
  let u := cpH.res.st.toState s p1
  have hrH : SS im s 2 2 u := sRun cpH rfl hcH s hp trivial
  have hupc : u.pc = pc + W 8 := rPc0 pc 8
  have hu_pres : RP [.x5] s u := sReg rfl s p1
  have hu_mem : ∀ q, u.getMem q = s.getMem q := sMem rfl s p1
  have hu5 : u.getReg .x5 = W (dst + 8 * n) := by
    simp only [u, SymState.toState_getReg, cpH.res, RegFile.get, E.eval, BinOp.eval, h11, h12]
    rw [W_shl3 o!, W_add]
  obtain ⟨v, hrL, hvpc, hv_pres, hv10, hv11, hvw, hvmem⟩ :=
    copy_loop_safe hcL n src dst u hn hupc
      ((hu_pres .x10 d!).trans h10) ((hu_pres .x11 d!).trans h11)
      hu5 hs8 hd8 hsvm hdvm hsz hdz hsep
  have hfJ : fetch im v = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [fAt hc 7 0x00008067#32 rfl v hvpc]; rfl
  have hrJ := step_jalr0_safe hfJ
  have hv1 : v.getReg .x1 = s.getReg .x1 := (hv_pres .x1 d!).trans (hu_pres .x1 d!)
  refine ⟨v.setPC (v.getReg .x1 &&& ~~~1#64),
    ssE ((hrH.trans hrL).trans hrJ) o! o!, by rw [hv1]; rfl,
    ?_, hv10, hv11, fun i hi => (hvw i hi).trans (hu_mem _), fun q hq => (hvmem q hq).trans (hu_mem q)⟩
  intro r hr
  exact (hv_pres r hr).trans (hu_pres r (fun h => hr (by simp [cpCl] at h ⊢; exact Or.inl h)))
def drCd : L32 := [
  0x00058813#32, 0x00000393#32, 0x00000293#32, 0x00028313#32, 0x00d2c463#32, 0x40570333#32, 0x00331313#32, 0x00650333#32,
  0x00033303#32, 0x006383b3#32, 0x02c2c063#32, 0x40c28333#32, 0x00d34463#32, 0x40670333#32, 0x00331313#32, 0x00650333#32,
  0x00033303#32, 0x406383b3#32, 0x0075b023#32, 0x00858593#32, 0x00128293#32, 0xfaf29ce3#32, 0x00080513#32, 0x00078693#32,
  0x00c70733#32, 0xfff70713#32, 0x00008067#32]
abbrev d27InitCode : L32 := drCd.take 3
abbrev d27AddChkCode : L32 := (drCd.drop 3).take 2
abbrev d27AddRefCode : L32 := (drCd.drop 5).take 1
abbrev d27AddLdCode : L32 := (drCd.drop 6).take 4
abbrev d27SubGateCode : L32 := (drCd.drop 10).take 1
abbrev d27SubChkCode : L32 := (drCd.drop 11).take 2
abbrev d27SubRefCode : L32 := (drCd.drop 13).take 1
abbrev d27SubLdCode : L32 := (drCd.drop 14).take 4
abbrev d27StoreCode : L32 := (drCd.drop 18).take 4
abbrev d27RetCode : L32 := (drCd.drop 22).take 4
shrincs_block d27I := symRun {} d27InitCode 0x1000#64 3
shrincs_block d27A := symRun {} d27AddChkCode 0x1000#64 2
shrincs_block d27AddRefBlk := symRun {} d27AddRefCode 0x1000#64 1
shrincs_block d27AL := symRun {} d27AddLdCode 0x1000#64 4
shrincs_block d27G := symRun {} d27SubGateCode 0x1000#64 1
shrincs_block d27SubChkBlk := symRun {} d27SubChkCode 0x1000#64 2
shrincs_block d27SubRefBlk := symRun {} d27SubRefCode 0x1000#64 1
shrincs_block d27L := symRun {} d27SubLdCode 0x1000#64 4
shrincs_block d27S := symRun {} d27StoreCode 0x1000#64 4
shrincs_block d27RetBlk := symRun {} d27RetCode 0x1000#64 4
def drCl : List Reg := [.x5, .x6, .x7, .x10, .x11, .x13, .x14, .x16]
theorem d27It {im : Image} {pc : Word} (hc : CodeAt im pc drCd)
    {w p k src dst L S x : Nat} {s : MS}
    (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hWL : widthAt w p k ≤ L) (hxS : x < S) (hSD : S ≤ dpDegree w p k)
    (hpc : s.pc = pc + W 12)
    (h5 : s.getReg .x5 = W x)
    (h7 : s.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))))
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W (dst + 8 * x))
    (h12 : s.getReg .x12 = W (widthAt w p k)) (h13 : s.getReg .x13 = W L)
    (h14 : s.getReg .x14 = W (dpDegree w p k)) (h15 : s.getReg .x15 = W S)
    (hhr : HR s w p k src L)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0) (hsvm : VM_HI ≤ src) (hdvm : VM_HI ≤ dst)
    (hsz : src + 8 * L ≤ MEMORY_BYTES) (hdz : dst + 8 * S ≤ MEMORY_BYTES)
    (hsep : src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) :
    ∃ t, SS im s (dpRow27Step (widthAt w p k) L x) (dpRow27Step (widthAt w p k) L x) t ∧
      t.pc = (if x + 1 < S then pc + W 12 else pc + W 88) ∧
      RP [.x5, .x6, .x7, .x11] s t ∧
      t.getReg .x5 = W (x + 1) ∧
      t.getReg .x7 = W (WDp.count w p (k + 1) x) ∧
      t.getReg .x11 = W (dst + 8 * (x + 1)) ∧
      t.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) ∧
      MEO [(dst + 8 * x, dst + 8 * (x + 1))] s t := by
  have hm := mem24
  set Ww := widthAt w p k
  set D := dpDegree w p k
  have hWw1 : 1 ≤ Ww := by unfold Ww widthAt; split <;> omega
  have hL_lt : L < 2 ^ 21 := by omega
  have hS_lt : S < 2 ^ 21 := by omega
  have hD_lt : D < 2 ^ 22 := by omega
  have hrAC := sRun d27A rfl (cSub hc 3 2 d!) s hpc trivial
  let pAC := d27A.res.pc.eval s + ((pc + W 12) - 0x1000#64)
  let u1 := d27A.res.st.toState s pAC
  have u1m : ∀ q, u1.getMem q = s.getMem q := sMem rfl s pAC
  have hu1_p : RP [.x6] s u1 := sReg rfl s pAC
  have hu1_6 : u1.getReg .x6 = W x := by
    simp only [u1, SymState.toState_getReg, d27A.res, RegFile.get, E.eval, h5, BitVec.add_zero]
  have u1p : u1.pc = if x < L then pc + W 24 else pc + W 20 := by
    dsimp only [u1, SymState.toState_pc, pAC]
    simp only [d27A.res, E.eval, CmpOp.eval, h5, h13]
    rw [W_slt_iff o! o!]
    by_cases hxl : x < L
    · rw [decide_eq_true hxl, if_pos rfl, if_pos hxl]; simpa only [show 4 * (3 + 3) = 24 from rfl] using rel_pc pc 3 3
    · rw [decide_eq_false hxl, if_neg d!, if_neg hxl]; simpa only [show 4 * (3 + 2) = 20 from rfl] using rel_pc pc 3 2
  let idx1 : Nat := if x < L then x else D - x
  have hidx1_lt : idx1 < L := by dsimp only [idx1]; split_ifs <;> omega
  have hidx1_8 : 8 * idx1 < 2 ^ 64 := by omega
  have hval1 : s.getMem (W (src + 8 * idx1)) = W (WDp.count w p k x) := by
    dsimp only [idx1]; split_ifs with hxl
    · exact hhr x hxl
    · exact hhr.read_reflect hw hl o! o!
  have hstep1 : ∃ u2, SS im s (2 + (if x < L then 0 else 1)) (2 + (if x < L then 0 else 1)) u2 ∧
      u2.pc = pc + W 24 ∧ RP [.x6] s u2 ∧
      u2.getReg .x6 = W idx1 ∧ ∀ q, u2.getMem q = s.getMem q := by
    by_cases hxl : x < L
    · rw [if_pos hxl] at u1p
      exact ⟨u1, ssE hrAC (by rw [if_pos hxl]; rfl) (by rw [if_pos hxl]; rfl),
        u1p, hu1_p, by simp [idx1, hxl, hu1_6], u1m⟩
    · rw [if_neg hxl] at u1p
      have hrAR := sRun d27AddRefBlk rfl (cSub hc 5 1 d!) u1 u1p trivial
      let pAR := d27AddRefBlk.res.pc.eval u1 + ((pc + W 20) - 0x1000#64)
      let u2 := d27AddRefBlk.res.st.toState u1 pAR
      refine ⟨u2, ssE (hrAC.trans hrAR) (by rw [if_neg hxl]; rfl) (by rw [if_neg hxl]; rfl),
        by dsimp only [u2, SymState.toState_pc, pAR]; simp only [d27AddRefBlk.res, E.eval]
           simpa only [show 4 * (5 + 1) = 24 from rfl] using rel_pc pc 5 1,
        hu1_p.trans (sReg rfl u1 pAR) ih! ih!, ?_,
        fun q => (sMem rfl u1 pAR q).trans (u1m q)⟩
      simp only [u2, SymState.toState_getReg, d27AddRefBlk.res, RegFile.get, E.eval, BinOp.eval,
        (hu1_p .x14 d!).trans h14, (hu1_p .x5 d!).trans h5]
      rw [W_sub o!]; simp [idx1, hxl]
  obtain ⟨u2, hst1, u2p, hu2_p, hu2_6, u2m⟩ := hstep1
  have hu2_10 : u2.getReg .x10 = W src := (hu2_p .x10 d!).trans h10
  have hu2_7 : u2.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))) :=
    (hu2_p .x7 d!).trans h7
  have hrAL := sRun d27AL rfl (cSub hc 6 4 d!) u2 u2p (by
    simp only [obligsSafe, d27AL.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval,
      hu2_6, hu2_10, BitVec.add_zero]
    rw [W_shl3 hidx1_8, W_add]
    exact safeWordVM o! o! o!)
  let pAL := d27AL.res.pc.eval u2 + ((pc + W 24) - 0x1000#64)
  let u3 := d27AL.res.st.toState u2 pAL
  have u3p : u3.pc = pc + W 40 := by
    dsimp only [u3, SymState.toState_pc, pAL]; simp only [d27AL.res, E.eval]
    simpa only [show 4 * (6 + 4) = 40 from rfl] using rel_pc pc 6 4
  have u3m : ∀ q, u3.getMem q = s.getMem q := fun q => (sMem rfl u2 pAL q).trans (u2m q)
  have hu3_p : RP [.x6, .x7] s u3 :=
    (hu2_p.mono d!).trans (sReg rfl u2 pAL) ih! ih!
  have hu3_7 : u3.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))) + W (WDp.count w p k x) := by
    simp only [u3, SymState.toState_getReg, d27AL.res, RegFile.get, E.eval, BinOp.eval,
      hu2_6, hu2_10, hu2_7, W_shl3 hidx1_8, W_add, BitVec.add_zero, u2m, hval1]
  have hu3_5 : u3.getReg .x5 = W x := (hu3_p .x5 d!).trans h5
  have hu3_12 : u3.getReg .x12 = W Ww := (hu3_p .x12 d!).trans h12
  have hrSG := sRun d27G rfl (cSub hc 10 1 d!) u3 u3p trivial
  let pSG := d27G.res.pc.eval u3 + ((pc + W 40) - 0x1000#64)
  let u4 := d27G.res.st.toState u3 pSG
  have u4m : ∀ q, u4.getMem q = s.getMem q := fun q => (sMem rfl u3 pSG q).trans (u3m q)
  have hu4_p0 : RP [] u3 u4 := sReg rfl u3 pSG
  have hu4_p : RP [.x6, .x7] s u4 :=
    hu3_p.trans (hu4_p0.mono d!) ih! ih!
  have u4p : u4.pc = if x < Ww then pc + W 72 else pc + W 44 := by
    dsimp only [u4, SymState.toState_pc, pSG]
    simp only [d27G.res, E.eval, CmpOp.eval, hu3_5, hu3_12]
    rw [W_slt_iff o! o!]
    by_cases hxw : x < Ww
    · rw [decide_eq_true hxw, if_pos rfl, if_pos hxw]; simpa only [show 4 * (10 + 8) = 72 from rfl] using rel_pc pc 10 8
    · rw [decide_eq_false hxw, if_neg d!, if_neg hxw]; simpa only [show 4 * (10 + 1) = 44 from rfl] using rel_pc pc 10 1
  have hstep3 : ∃ u5, SS im u3 (1 + (if x < Ww then 0 else 6 + (if x - Ww < L then 0 else 1)))
      (1 + (if x < Ww then 0 else 6 + (if x - Ww < L then 0 else 1))) u5 ∧
      u5.pc = pc + W 72 ∧ RP [.x6, .x7] u3 u5 ∧
      u5.getReg .x7 = W (WDp.count w p (k + 1) x) ∧ ∀ q, u5.getMem q = s.getMem q := by
    by_cases hxw : x < Ww
    · rw [if_pos hxw] at u4p
      refine ⟨u4, ssE hrSG (by rw [if_pos hxw]; rfl) (by rw [if_pos hxw]; rfl),
        u4p, hu4_p0.mono d!, ?_, u4m⟩
      rw [hu4_p0 .x7 d!, hu3_7]
      cases x with
      | zero => simp only [if_true, BitVec.zero_add, WDp.count_zero w p k hw]
      | succ y =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_neg, not_false_eq_true, Nat.add_sub_cancel]
        exact dp_step_add hxw
    · rw [if_neg hxw] at u4p
      have hrSC := sRun d27SubChkBlk rfl (cSub hc 11 2 d!) u4 u4p trivial
      let pSC := d27SubChkBlk.res.pc.eval u4 + ((pc + W 44) - 0x1000#64)
      let v1 := d27SubChkBlk.res.st.toState u4 pSC
      have hv1_m : ∀ q, v1.getMem q = s.getMem q := fun q => (sMem rfl u4 pSC q).trans (u4m q)
      have hv1_p : RP [.x6] u4 v1 := sReg rfl u4 pSC
      have hu4_5 : u4.getReg .x5 = W x := (hu4_p .x5 d!).trans h5
      have hu4_12 : u4.getReg .x12 = W Ww := (hu4_p .x12 d!).trans h12
      have hu4_13 : u4.getReg .x13 = W L := (hu4_p .x13 d!).trans h13
      have hv1_6 : v1.getReg .x6 = W (x - Ww) := by
        simp only [v1, SymState.toState_getReg, d27SubChkBlk.res, RegFile.get, E.eval, BinOp.eval, hu4_5, hu4_12]
        exact W_sub o!
      have hv1_pc : v1.pc = if x - Ww < L then pc + W 56 else pc + W 52 := by
        dsimp only [v1, SymState.toState_pc, pSC]
        simp only [d27SubChkBlk.res, E.eval, BinOp.eval, CmpOp.eval, hu4_5, hu4_12, hu4_13]
        rw [W_sub o!, W_slt_iff o! o!]
        by_cases hjl : x - Ww < L
        · rw [decide_eq_true hjl, if_pos rfl, if_pos hjl]; simpa only [show 4 * (11 + 3) = 56 from rfl] using rel_pc pc 11 3
        · rw [decide_eq_false hjl, if_neg d!, if_neg hjl]; simpa only [show 4 * (11 + 2) = 52 from rfl] using rel_pc pc 11 2
      let idx2 : Nat := if x - Ww < L then x - Ww else D - (x - Ww)
      have hidx2_lt : idx2 < L := by dsimp only [idx2]; split_ifs <;> omega
      have hidx2_8 : 8 * idx2 < 2 ^ 64 := by omega
      have hval2 : s.getMem (W (src + 8 * idx2)) = W (WDp.count w p k (x - Ww)) := by
        dsimp only [idx2]; split_ifs with hjl
        · exact hhr (x - Ww) hjl
        · exact hhr.read_reflect hw hl o! o!
      have hsubIdx : ∃ v2, SS im u4 (2 + (if x - Ww < L then 0 else 1)) (2 + (if x - Ww < L then 0 else 1)) v2 ∧
          v2.pc = pc + W 56 ∧ RP [.x6] u4 v2 ∧
          v2.getReg .x6 = W idx2 ∧ ∀ q, v2.getMem q = s.getMem q := by
        by_cases hjl : x - Ww < L
        · rw [if_pos hjl] at hv1_pc
          exact ⟨v1, ssE hrSC (by rw [if_pos hjl]; rfl) (by rw [if_pos hjl]; rfl),
            hv1_pc, hv1_p, by simp [idx2, hjl, hv1_6], hv1_m⟩
        · rw [if_neg hjl] at hv1_pc
          have hrSR := sRun d27SubRefBlk rfl (cSub hc 13 1 d!) v1 hv1_pc trivial
          let pSR := d27SubRefBlk.res.pc.eval v1 + ((pc + W 52) - 0x1000#64)
          let v2 := d27SubRefBlk.res.st.toState v1 pSR
          refine ⟨v2, ssE (hrSC.trans hrSR) (by rw [if_neg hjl]; rfl) (by rw [if_neg hjl]; rfl),
            by dsimp only [v2, SymState.toState_pc, pSR]; simp only [d27SubRefBlk.res, E.eval]
               simpa only [show 4 * (13 + 1) = 56 from rfl] using rel_pc pc 13 1,
            hv1_p.trans (sReg rfl v1 pSR) ih! ih!, ?_,
            fun q => (sMem rfl v1 pSR q).trans (hv1_m q)⟩
          simp only [v2, SymState.toState_getReg, d27SubRefBlk.res, RegFile.get, E.eval, BinOp.eval,
            (hv1_p .x14 d!).trans ((hu4_p .x14 d!).trans h14), hv1_6]
          rw [W_sub o!]; simp [idx2, hjl]
      obtain ⟨v2, hstS, hv2_pc, hv2_p, hv2_6, hv2_m⟩ := hsubIdx
      have hv2_10 : v2.getReg .x10 = W src := (hv2_p .x10 d!).trans ((hu4_p .x10 d!).trans h10)
      have hv2_7 : v2.getReg .x7 = u3.getReg .x7 := (hv2_p .x7 d!).trans (hu4_p0 .x7 d!)
      have hrSL := sRun d27L rfl (cSub hc 14 4 d!) v2 hv2_pc (by
        simp only [obligsSafe, d27L.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval,
          hv2_6, hv2_10, BitVec.add_zero]
        rw [W_shl3 hidx2_8, W_add]
        exact safeWordVM o! o! o!)
      let pSL := d27L.res.pc.eval v2 + ((pc + W 56) - 0x1000#64)
      let u5 := d27L.res.st.toState v2 pSL
      refine ⟨u5, ssE ((hrSG.trans hstS).trans hrSL)
        (by rw [if_neg hxw]; dsimp only [d27G.res, d27L.res]; omega)
        (by rw [if_neg hxw]; dsimp only [d27G.res, d27L.res]; omega),
        by dsimp only [u5, SymState.toState_pc, pSL]; simp only [d27L.res, E.eval]
           simpa only [show 4 * (14 + 4) = 72 from rfl] using rel_pc pc 14 4,
        (hu4_p0.mono d!).trans ((hv2_p.mono d!).trans (sReg rfl v2 pSL)
          ih! ih!) ih! ih!, ?_,
        fun q => (sMem rfl v2 pSL q).trans (hv2_m q)⟩
      simp only [u5, SymState.toState_getReg, d27L.res, RegFile.get, E.eval, BinOp.eval,
        hv2_6, hv2_10, hv2_7, hu3_7, W_shl3 hidx2_8, W_add, BitVec.add_zero, hv2_m, hval2]
      cases x with
      | zero => omega
      | succ y =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_neg, not_false_eq_true, Nat.add_sub_cancel]
        exact dp_step_sub o!
  obtain ⟨u5, hst3, u5p, hu5_p, hu5_7, u5m⟩ := hstep3
  have hu5_p_s : RP [.x6, .x7] s u5 := hu3_p.trans hu5_p ih! ih!
  have hu5_5 : u5.getReg .x5 = W x := (hu5_p_s .x5 d!).trans h5
  have hu5_11 : u5.getReg .x11 = W (dst + 8 * x) := (hu5_p_s .x11 d!).trans h11
  have hu5_15 : u5.getReg .x15 = W S := (hu5_p_s .x15 d!).trans h15
  have hrST := sRun d27S rfl (cSub hc 18 4 d!) u5 u5p (by
    simp only [obligsSafe, d27S.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      hu5_11, BitVec.add_zero]
    exact safeWordVM o! o! o!)
  let pST := d27S.res.pc.eval u5 + ((pc + W 72) - 0x1000#64)
  let t := d27S.res.st.toState u5 pST
  have ht_p : RP [.x5, .x6, .x7, .x11] s t :=
    (hu5_p_s.mono d!).trans ((sReg (clob := [.x5, .x11]) rfl u5 pST).mono d!) ih! ih!
  have ht_5 : t.getReg .x5 = W (x + 1) := by
    simp only [t, SymState.toState_getReg, d27S.res, RegFile.get, E.eval, BinOp.eval, hu5_5, W_add]
  have ht_7 : t.getReg .x7 = W (WDp.count w p (k + 1) x) :=
    ((sReg (clob := [.x5, .x11]) rfl u5 pST) .x7 d!).trans hu5_7
  have ht_11 : t.getReg .x11 = W (dst + 8 * (x + 1)) := by
    simp only [t, SymState.toState_getReg, d27S.res, RegFile.get, E.eval, BinOp.eval, hu5_11, W_add]
    exact congrArg W o!
  have ht_pc : t.pc = if x + 1 < S then pc + W 12 else pc + W 88 := by
    dsimp only [t, SymState.toState_pc, pST]
    simp only [d27S.res, E.eval, BinOp.eval, CmpOp.eval, hu5_5, hu5_15, W_add]
    rw [W_bne_iff o! o!]
    by_cases hlt : x + 1 < S
    · rw [decide_eq_true o!, if_pos rfl, if_pos hlt]
      have h1 : W (0x1000 - 4 * 15) = 0x1000#64 - W 60 := by decide
      change (0xfc4#64 : Word) + (pc + W 72 - 0x1000#64) = pc + W 12; bv_omega
    · rw [decide_eq_false o!, if_neg d!, if_neg hlt]
      simpa only [show 4 * (18 + 4) = 88 from rfl] using rel_pc pc 18 4
  have ht_mem : t.getMem (W (dst + 8 * x)) = W (WDp.count w p (k + 1) x) := by
    simp only [t, SymState.toState_getMem, d27S.res, memEval, Addr.eval, E.eval, hu5_11, BitVec.add_zero, if_true, hu5_7]
  have ht_out : MEO [(dst + 8 * x, dst + 8 * (x + 1))] s t := by
    have h1 : MEO [(dst + 8 * x, dst + 8 * x + 8)] u5 t := by
      apply region u5 pST .x11 hu5_11 (len := 8) o!
      intro kv hk; simp only [d27S.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    rw [show dst + 8 * x + 8 = dst + 8 * (x + 1) by omega] at h1
    exact fun q hq => (h1 q hq).trans (u5m q)
  refine ⟨t, ssE (((hst1.trans hrAL).trans hst3).trans hrST)
    (by dsimp only [d27AL.res, d27S.res]; unfold dpRow27Step; omega)
    (by dsimp only [d27AL.res, d27S.res]; unfold dpRow27Step; omega),
    ht_pc, ht_p, ht_5, ht_7, ht_11, ht_mem, ht_out⟩
theorem d27Lp {im : Image} {pc : Word} (hc : CodeAt im pc drCd)
    {w p k src dst L S : Nat}
    (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hWL : widthAt w p k ≤ L) (hSD : S ≤ dpDegree w p k)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0) (hsvm : VM_HI ≤ src) (hdvm : VM_HI ≤ dst)
    (hsz : src + 8 * L ≤ MEMORY_BYTES) (hdz : dst + 8 * S ≤ MEMORY_BYTES)
    (hsep : src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src) :
    ∀ (rem x : Nat) (s : MS), 1 ≤ rem → x + rem = S →
      s.pc = pc + W 12 → s.getReg .x5 = W x →
      s.getReg .x7 = (if x = 0 then 0#64 else W (WDp.count w p (k + 1) (x - 1))) →
      s.getReg .x10 = W src → s.getReg .x11 = W (dst + 8 * x) →
      s.getReg .x12 = W (widthAt w p k) → s.getReg .x13 = W L →
      s.getReg .x14 = W (dpDegree w p k) → s.getReg .x15 = W S →
      HR s w p k src L →
      ∃ t, SS im s (dpRow27Sum (widthAt w p k) L S - dpRow27Sum (widthAt w p k) L x)
          (dpRow27Sum (widthAt w p k) L S - dpRow27Sum (widthAt w p k) L x) t ∧
        t.pc = pc + W 88 ∧ RP [.x5, .x6, .x7, .x11] s t ∧
        t.getReg .x11 = W (dst + 8 * S) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * (x + i))) = W (WDp.count w p (k + 1) (x + i))) ∧
        MEO [(dst + 8 * x, dst + 8 * S)] s t := by
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro x s _ hxr hpc h5 h7 h10 h11 h12 h13 h14 h15 hhr
    obtain ⟨u, hst, hupc, hup, hu5, hu7, hu11, hum, huout⟩ :=
      d27It hc hw hl hWL o! hSD hpc h5 h7 h10 h11 h12 h13 h14 h15 hhr hs8 hd8 hsvm hdvm hsz hdz hsep
    have hmono : ∀ a b, a ≤ b → dpRow27Sum (widthAt w p k) L a ≤ dpRow27Sum (widthAt w p k) L b := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | step _ ih' => exact ih'.trans (by rw [dpRow27Sum]; omega)
    cases r with
    | zero =>
      have hS : x + 1 = S := by omega
      rw [if_neg o!] at hupc
      have hdiff : dpRow27Sum (widthAt w p k) L S - dpRow27Sum (widthAt w p k) L x = dpRow27Step (widthAt w p k) L x := by
        rw [← hS, dpRow27Sum]; omega
      refine ⟨u, by rw [hdiff]; exact hst, hupc, hup, by rw [hu11, hS], ?_, by rw [← hS]; exact huout⟩
      intro i hi; obtain rfl : i = 0 := by omega
      simpa using hum
    | succ r' =>
      rw [if_pos o!] at hupc
      have huhr : HR u w p k src L :=
        hhr.keep huout hsz (by rcases hsep with h | h <;> [left; right] <;> omega)
      obtain ⟨t, hst2, htpc, htp, ht11, htm, htout⟩ :=
        ih (x + 1) u o! o! hupc hu5
          (by rw [if_neg o!, Nat.add_sub_cancel]; exact hu7)
          ((hup .x10 d!).trans h10) hu11
          ((hup .x12 d!).trans h12) ((hup .x13 d!).trans h13)
          ((hup .x14 d!).trans h14) ((hup .x15 d!).trans h15) huhr
      have hsum : dpRow27Step (widthAt w p k) L x +
          (dpRow27Sum (widthAt w p k) L S - dpRow27Sum (widthAt w p k) L (x + 1)) =
          dpRow27Sum (widthAt w p k) L S - dpRow27Sum (widthAt w p k) L x := by
        have hle := hmono (x + 1) S o!; rw [dpRow27Sum] at hle ⊢; omega
      refine ⟨t, ssE (hst.trans hst2) hsum hsum, htpc,
        hup.trans htp ih! ih!, ht11, ?_, mTS huout htout o! o!⟩
      intro i hi; cases i with
      | zero => rw [Nat.add_zero]; have hm := mem24; exact (read_away htout o! (.inl o!)).trans hum
      | succ i' => have h := htm i' o!; rwa [show x + 1 + i' = x + (i' + 1) by omega] at h
theorem drRun {im : Image} {pc : Word} (hc : CodeAt im pc drCd)
    {w p k src dst L S : Nat} {s : MS}
    (hw : 1 < w) (hl : dpDegree w p k < 2 * L)
    (hWL : widthAt w p k ≤ L) (hWS : widthAt w p k < S) (hSD : S ≤ dpDegree w p k)
    (hpc : s.pc = pc)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst)
    (h12 : s.getReg .x12 = W (widthAt w p k)) (h13 : s.getReg .x13 = W L)
    (h14 : s.getReg .x14 = W (dpDegree w p k)) (h15 : s.getReg .x15 = W S)
    (hhr : HR s w p k src L)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsz : src + 8 * L ≤ MEMORY_BYTES) (hdz : dst + 8 * S ≤ MEMORY_BYTES)
    (hsep : src + 8 * L ≤ dst ∨ dst + 8 * S ≤ src)
    (hsvm : VM_HI ≤ src := by decide) (hdvm : VM_HI ≤ dst := by decide) :
    ∃ t, SS im s (dpRow27Cost (widthAt w p k) L S) (dpRow27Cost (widthAt w p k) L S) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RP drCl s t ∧
      t.getReg .x10 = W dst ∧ t.getReg .x11 = W (dst + 8 * S) ∧
      t.getReg .x12 = W (widthAt w p k) ∧ t.getReg .x13 = W S ∧
      t.getReg .x14 = W (dpDegree w p (k + 1)) ∧ t.getReg .x15 = W S ∧
      HR t w p (k + 1) dst S ∧ MEO [(dst, dst + 8 * S)] s t := by
  have hm := mem24; set Ww := widthAt w p k
  have hWw1 : 1 ≤ Ww := by unfold Ww widthAt; split <;> omega
  have hrI := sRun d27I rfl (by simpa [d27InitCode] using cSub hc 0 3 d!) s hpc trivial
  let pI := d27I.res.pc.eval s + (pc - 0x1000#64)
  let u1 := d27I.res.st.toState s pI
  have u1p : u1.pc = pc + W 12 := rPc0 pc 12
  have u1m : ∀ q, u1.getMem q = s.getMem q := sMem rfl s pI
  have hu1_p : RP [.x5, .x7, .x16] s u1 := sReg rfl s pI
  have hu1_16 : u1.getReg .x16 = W dst := by
    simp only [u1, SymState.toState_getReg, d27I.res, RegFile.get, E.eval, h11, BitVec.add_zero]
  obtain ⟨u2, hrL, u2p, hu2_p, hu2_11, hu2_rows, u2m⟩ :=
    d27Lp hc hw hl hWL hSD hs8 hd8 hsvm hdvm hsz hdz hsep S 0 u1 o! (Nat.zero_add S) u1p
      rfl (by rw [if_pos rfl]; rfl) ((hu1_p .x10 d!).trans h10)
      (by simpa using (hu1_p .x11 d!).trans h11)
      ((hu1_p .x12 d!).trans h12) ((hu1_p .x13 d!).trans h13)
      ((hu1_p .x14 d!).trans h14) ((hu1_p .x15 d!).trans h15)
      (fun i hi => (u1m _).trans (hhr i hi))
  have hrRet := sRun d27RetBlk rfl (cSub hc 22 4 d!) u2 u2p trivial
  let pRet := d27RetBlk.res.pc.eval u2 + ((pc + W 88) - 0x1000#64)
  let w1 := d27RetBlk.res.st.toState u2 pRet
  have hw1_pc : w1.pc = pc + W 104 := by
    dsimp only [w1, SymState.toState_pc, pRet]; simp only [d27RetBlk.res, E.eval]
    simpa only [show 4 * (22 + 4) = 104 from rfl] using rel_pc pc 22 4
  have hw1_m : ∀ q, w1.getMem q = u2.getMem q := sMem rfl u2 pRet
  have hw1_p : RP [.x10, .x13, .x14] u2 w1 := sReg rfl u2 pRet
  have hret_f : fetch im w1 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [fAt hc 26 0x00008067#32 rfl w1 hw1_pc]; rfl
  have hrJ := step_jalr0_safe hret_f
  have u2r : RP [.x5, .x6, .x7, .x11, .x16] s u2 :=
    (hu1_p.mono d!).trans (hu2_p.mono d!) ih! ih!
  have hu2_12 : u2.getReg .x12 = W Ww := (u2r .x12 d!).trans h12
  have hu2_14 : u2.getReg .x14 = W (dpDegree w p k) := (u2r .x14 d!).trans h14
  have hu2_15 : u2.getReg .x15 = W S := (u2r .x15 d!).trans h15
  have hw1_1 : w1.getReg .x1 = s.getReg .x1 := (hw1_p .x1 d!).trans (u2r .x1 d!)
  have hw1_10 : w1.getReg .x10 = W dst := by
    simp only [w1, SymState.toState_getReg, d27RetBlk.res, RegFile.get, E.eval, (hu2_p .x16 d!).trans hu1_16]
  have hw1_13 : w1.getReg .x13 = W S := by
    simp only [w1, SymState.toState_getReg, d27RetBlk.res, RegFile.get, E.eval, hu2_15]
  have hw1_14 : w1.getReg .x14 = W (dpDegree w p (k + 1)) := by
    simp only [w1, SymState.toState_getReg, d27RetBlk.res, RegFile.get, E.eval, BinOp.eval,
      hu2_14, hu2_12, WDp.degree_succ hw p k]
    rw [W_add, W_sub1 o! o!]; exact congrArg W o!
  have htot : d27I.res.steps + (dpRow27Sum Ww L S - dpRow27Sum Ww L 0) + d27RetBlk.res.steps + 1 = dpRow27Cost Ww L S := by
    dsimp only [d27I.res, d27RetBlk.res]; rw [dpRow27Sum_eq, dpRow27Sum, Nat.sub_zero, dpRow27Cost]; omega
  refine ⟨w1.setPC (w1.getReg .x1 &&& ~~~1#64),
    ssE (((hrI.trans hrL).trans hrRet).trans hrJ) htot htot,
    by change w1.getReg .x1 &&& ~~~1#64 = _; rw [hw1_1],
    (u2r.mono d!).trans (hw1_p.mono d!) ih! ih!,
    hw1_10, (hw1_p .x11 d!).trans hu2_11, (hw1_p .x12 d!).trans hu2_12,
    hw1_13, hw1_14, (hw1_p .x15 d!).trans hu2_15,
    fun i hi => (hw1_m _).trans (by simpa using hu2_rows i hi),
    fun q hq => (hw1_m q).trans ((u2m q (by simpa using hq)).trans (u1m q))⟩
def dcCd : L32 := [
  0x00008993#32, 0x00360293#32, 0x0012d293#32, 0x00100313#32, 0x0065b023#32, 0x00858593#32, 0xfff28293#32, 0xfe029ae3#32,
  0x00058513#32, 0x0065b023#32, 0x00858593#32, 0x00130313#32, 0xfe667ae3#32, 0x00060693#32, 0xfff60713#32, 0x00171713#32,
  0x00c707b3#32, 0x00178793#32, 0x0017d793#32, 0xf49ff0ef#32, 0xfff90913#32, 0xfe0916e3#32, 0x00098067#32]
def dcC (W0 : Nat) : Nat → Nat
  | 0 => 4 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + 1
  | cnt + 1 =>
    let k := cnt + 2
    dcC W0 cnt + 3 + 1 + dpRow27Cost W0 (chainSpan W0 k) (chainSpan W0 (k + 1)) + 2
abbrev ch23HeadCode : L32 := dcCd.take 4
abbrev ch23Fill1Code : L32 := (dcCd.drop 4).take 4
abbrev ch23MidCode : L32 := (dcCd.drop 8).take 1
abbrev ch23RampCode : L32 := (dcCd.drop 9).take 4
abbrev ch23SetupCode : L32 := (dcCd.drop 13).take 3
abbrev ch23PreCode : L32 := (dcCd.drop 16).take 3
abbrev ch23PostCode : L32 := (dcCd.drop 20).take 2
shrincs_block c23H := symRun {} ch23HeadCode 0x1000#64 4
shrincs_block c23F := symRun {} ch23Fill1Code 0x1000#64 4
shrincs_block ch23MidBlk := symRun {} ch23MidCode 0x1000#64 1
shrincs_block c23R := symRun {} ch23RampCode 0x1000#64 4
shrincs_block ch23SetupBlk := symRun {} ch23SetupCode 0x1000#64 3
shrincs_block ch23PreBlk := symRun {} ch23PreCode 0x1000#64 3
shrincs_block ch23PostBlk := symRun {} ch23PostCode 0x1000#64 2
def ch23LoopClob : List Reg := .x1 :: .x15 :: .x18 :: drCl
def ch23Clob : List Reg := .x1 :: .x15 :: .x18 :: .x19 :: drCl
theorem c23F1 {im : Image} {pc : Word} (hc : CodeAt im (pc + W 16) ch23Fill1Code) :
    ∀ (rem dst : Nat) (s : MS), 1 ≤ rem →
      s.pc = pc + W 16 → s.getReg .x11 = W dst → s.getReg .x5 = W rem → s.getReg .x6 = 1#64 →
      dst % 8 = 0 → VM_HI ≤ dst → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, SS im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 32 ∧
        RP [.x5, .x11] s t ∧ t.getReg .x11 = W (dst + 8 * rem) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = 1#64) ∧
        MEO [(dst, dst + 8 * rem)] s t := by
  have hm := mem24
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro dst s _ hpc h11 h5 h6 hd8 hdvm hdz
    let p1 := c23F.res.pc.eval s + ((pc + W 16) - 0x1000#64)
    let u := c23F.res.st.toState s p1
    have hrun : SS im s 4 4 u := sRun c23F rfl hc s hpc (by
      simp only [obligsSafe, c23F.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h11, BitVec.add_zero, W]
      exact safeWordVM hd8 o! hdvm)
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, c23F.res, RegFile.get, E.eval, BinOp.eval, h11, W_add]
    have hu5 : u.getReg .x5 = W r := by
      simp only [u, SymState.toState_getReg, c23F.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [W_sub1 o! o!]; exact congrArg W o!
    have hu_pres : RP [.x5, .x11] s u := sReg rfl s p1
    have huw : u.getMem (W dst) = 1#64 := by
      simp only [u, SymState.toState_getMem, c23F.res, memEval, Addr.eval, E.eval, h11, h6, BitVec.add_zero, if_true]
    have humem : MEO [(dst, dst + 8)] s u := by
      apply region s p1 .x11 h11 (len := 8) o!
      intro kv hk; simp only [c23F.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if r = 0 then pc + W 32 else pc + W 16 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [c23F.res, E.eval, BinOp.eval, CmpOp.eval, h5]
      rw [W_sub1 o! o!, show r + 1 - 1 = r by omega,
        show (0#64 : Word) = W 0 from rfl, W_bne_iff o! d!]
      by_cases hr0 : r = 0
      · rw [decide_eq_false o!, if_neg d!, if_pos hr0]; simpa only [show 4 * (4 + 4) = 32 from rfl] using rel_pc pc 4 4
      · rw [decide_eq_true o!, if_pos rfl, if_neg hr0]; simpa only [show 4 * (4 + 0) = 16 from rfl] using rel_pc pc 4 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu11, ?_, humem⟩
      intro i hi; obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht11, htw, htmem⟩ :=
        ih (dst + 8) u o! hupc hu11 hu5 ((hu_pres .x6 d!).trans h6) o! o! o!
      refine ⟨t, ssE (hrun.trans hrt) o! o!, htpc,
        hu_pres.trans htpres ih! ih!,
        by rw [ht11]; exact congrArg W o!, ?_,
        mTS humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) o! o!⟩
      intro i hi; cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero]; exact (read_away htmem o! (.inl o!)).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega] using htw j o!
theorem c23Rm {im : Image} {pc : Word} (hc : CodeAt im (pc + W 36) ch23RampCode)
    {W0 : Nat} (hW0 : W0 < 2 ^ 20) :
    ∀ (rem v dst : Nat) (s : MS), 1 ≤ rem → v + rem = W0 + 1 →
      s.pc = pc + W 36 → s.getReg .x11 = W dst → s.getReg .x6 = W v → s.getReg .x12 = W W0 →
      dst % 8 = 0 → VM_HI ≤ dst → dst + 8 * rem ≤ MEMORY_BYTES →
      ∃ t, SS im s (4 * rem) (4 * rem) t ∧ t.pc = pc + W 52 ∧
        RP [.x6, .x11] s t ∧ t.getReg .x11 = W (dst + 8 * rem) ∧
        (∀ i < rem, t.getMem (W (dst + 8 * i)) = W (v + i)) ∧
        MEO [(dst, dst + 8 * rem)] s t := by
  have hm := mem24
  intro rem; induction rem with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    intro v dst s _ hvW hpc h11 h6 h12 hd8 hdvm hdz
    let p1 := c23R.res.pc.eval s + ((pc + W 36) - 0x1000#64)
    let u := c23R.res.st.toState s p1
    have hrun : SS im s 4 4 u := sRun c23R rfl hc s hpc (by
      simp only [obligsSafe, c23R.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h11, BitVec.add_zero, W]
      exact safeWordVM hd8 o! hdvm)
    have hu11 : u.getReg .x11 = W (dst + 8) := by
      simp only [u, SymState.toState_getReg, c23R.res, RegFile.get, E.eval, BinOp.eval, h11, W_add]
    have hu6 : u.getReg .x6 = W (v + 1) := by
      simp only [u, SymState.toState_getReg, c23R.res, RegFile.get, E.eval, BinOp.eval, h6, W_add]
    have hu_pres : RP [.x6, .x11] s u := sReg rfl s p1
    have huw : u.getMem (W dst) = W v := by
      simp only [u, SymState.toState_getMem, c23R.res, memEval, Addr.eval, E.eval, h11, h6, BitVec.add_zero, if_true]
    have humem : MEO [(dst, dst + 8)] s u := by
      apply region s p1 .x11 h11 (len := 8) o!
      intro kv hk; simp only [c23R.res, List.mem_cons, List.not_mem_nil, or_false] at hk
      exact ⟨0, by decide, hk ▸ rfl⟩
    have hupc : u.pc = if r = 0 then pc + W 52 else pc + W 36 := by
      dsimp only [u, SymState.toState_pc, p1]
      simp only [c23R.res, E.eval, BinOp.eval, CmpOp.eval, h12, h6, W_add]
      rw [W_ult_iff o! o!]
      by_cases hr0 : r = 0
      · rw [decide_eq_true o!, Bool.not_true, if_neg d!, if_pos hr0]; simpa only [show 4 * (9 + 4) = 52 from rfl] using rel_pc pc 9 4
      · rw [decide_eq_false o!, Bool.not_false, if_pos rfl, if_neg hr0]; simpa only [show 4 * (9 + 0) = 36 from rfl] using rel_pc pc 9 0
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hrun, hupc, hu_pres, hu11, ?_, humem⟩
      intro i hi; obtain rfl : i = 0 := by omega
      simpa using huw
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrt, htpc, htpres, ht11, htw, htmem⟩ :=
        ih (v + 1) (dst + 8) u o! o! hupc hu11 hu6 ((hu_pres .x12 d!).trans h12)
          o! o! o!
      refine ⟨t, ssE (hrun.trans hrt) o! o!, htpc,
        hu_pres.trans htpres ih! ih!,
        by rw [ht11]; exact congrArg W o!, ?_,
        mTS humem (by simpa only [show dst + 8 + 8 * (r' + 1) = dst + 8 * (r' + 1 + 1) by omega] using htmem) o! o!⟩
      intro i hi; cases i with
      | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact (read_away htmem o! (.inl o!)).trans huw
      | succ j => simpa only [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega, show v + 1 + j = v + (j + 1) by omega] using htw j o!
theorem dcRun {im : Image}
    (hcR : CodeAt im 0x2d44#64 drCd) (hcC : CodeAt im 0x2db0#64 dcCd)
    {w p W0 cnt dst : Nat} {s : MS}
    (hw : 1 < w) (hW0 : 4 ≤ W0) (hW_le : W0 ≤ 54) (hcnt : 1 ≤ cnt)
    (hconst : ∀ j < 2 + cnt, widthAt w p j = W0)
    (hpc : s.pc = 0x2db0#64)
    (h11 : s.getReg .x11 = W dst) (h12 : s.getReg .x12 = W W0) (h18 : s.getReg .x18 = W cnt)
    (hd8 : dst % 8 = 0) (hdz : dst + 8 * chainStart W0 (3 + cnt) ≤ MEMORY_BYTES)
    (hdvm : VM_HI ≤ dst := by decide) :
    ∃ t, SS im s (dcC W0 cnt) (dcC W0 cnt) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RP ch23Clob s t ∧
      t.getReg .x10 = W (dst + 8 * chainStart W0 (2 + cnt)) ∧
      t.getReg .x11 = W (dst + 8 * chainStart W0 (3 + cnt)) ∧
      t.getReg .x12 = W W0 ∧ t.getReg .x13 = W (chainSpan W0 (2 + cnt)) ∧
      t.getReg .x14 = W (dpDegree w p (2 + cnt)) ∧
      (∀ r ≤ 2 + cnt, HR t w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) ∧
      MEO [(dst, dst + 8 * chainStart W0 (3 + cnt))] s t := by
  have hm := mem24
  set pcC : Word := 0x2db0#64
  have hdeg : ∀ r ≤ 2 + cnt, dpDegree w p r = r * (W0 - 1) := by
    intro r hr; induction r with
    | zero => simp [dpDegree]
    | succ j ih => rw [WDp.degree_succ hw p j, ih o!, hconst j o!]; ring
  have hspan1 : chainSpan W0 1 = (W0 - 1) / 2 + 1 := rfl
  have hspan2 : chainSpan W0 2 = W0 := by change (2 * (W0 - 1)) / 2 + 1 = W0; omega
  have hst0 : chainStart W0 0 = 0 := rfl
  have hst1 : chainStart W0 1 = 1 := rfl
  have hst2 : chainStart W0 2 = (W0 - 1) / 2 + 2 := by simp only [chainStart, chainSpan]; omega
  have hst3 : chainStart W0 3 = (W0 - 1) / 2 + 2 + W0 := by rw [chainStart, hst2, hspan2]
  have hmono : ∀ a b, a ≤ b → chainStart W0 a ≤ chainStart W0 b := by
    intro a b hab; induction hab with | refl => exact le_rfl | step _ ih => simp only [chainStart]; omega
  have hcnt_lt : cnt < 2 ^ 24 := by
    have hge : ∀ n, n ≤ chainStart W0 n := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [chainStart]
        have hsp : 1 ≤ chainSpan W0 k := by cases k with | zero => simp [chainSpan] | succ k' => cases k' with | zero => simp [chainSpan] | succ _ => simp [chainSpan]
        omega
    have := hge (3 + cnt); omega
  let pH := c23H.res.pc.eval s + (pcC - 0x1000#64)
  let u1 := c23H.res.st.toState s pH
  have hrH : SS im s 4 4 u1 := sRun c23H rfl (by simpa [ch23HeadCode] using cSub hcC 0 4 d!) s hpc trivial
  have u1p : u1.pc = pcC + W 16 := rPc0 pcC 16
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q := sMem rfl s pH
  have u1r : RP [.x5, .x6, .x19] s u1 := sReg rfl s pH
  have hu1_19 : u1.getReg .x19 = s.getReg .x1 := by simp only [u1, SymState.toState_getReg, c23H.res, RegFile.get, E.eval]
  have hu1_5 : u1.getReg .x5 = W ((W0 - 1) / 2 + 2) := by
    simp only [u1, SymState.toState_getReg, c23H.res, RegFile.get, E.eval, BinOp.eval, h12]
    rw [W_add, W_shr1 o!]; exact congrArg W o!
  have hu1_6 : u1.getReg .x6 = 1#64 := rfl
  obtain ⟨u2, hrF1, u2p, u2r, hu2_11, hu2_w, u2m⟩ :=
    c23F1 (cSub hcC 4 4 d!) ((W0 - 1) / 2 + 2) dst u1 o! u1p
      ((u1r .x11 d!).trans h11) hu1_5 hu1_6 hd8 hdvm (by have := hmono 2 (3 + cnt) o!; rw [hst2] at this; omega)
  let pM := ch23MidBlk.res.pc.eval u2 + ((pcC + W 32) - 0x1000#64)
  let u3 := ch23MidBlk.res.st.toState u2 pM
  have hrM : SS im u2 1 1 u3 := sRun ch23MidBlk rfl (cSub hcC 8 1 d!) u2 u2p trivial
  have u3p : u3.pc = pcC + W 36 := rel_pc pcC 8 1
  have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := sMem rfl u2 pM
  have u3r : RP [.x10] u2 u3 := sReg rfl u2 pM
  have hu3_10 : u3.getReg .x10 = W (dst + 8 * chainStart W0 2) := by
    simp only [u3, SymState.toState_getReg, ch23MidBlk.res, RegFile.get, E.eval, hu2_11, hst2]
  have hu3_6 : u3.getReg .x6 = W 1 := (u3r .x6 d!).trans ((u2r .x6 d!).trans hu1_6)
  obtain ⟨u4, hrRm, u4p, u4r, hu4_11, hu4_w, u4m⟩ :=
    c23Rm (cSub hcC 9 4 d!) o! W0 1 (dst + 8 * chainStart W0 2) u3
      o! o! u3p (by rw [u3r .x11 d!, hu2_11, hst2]) hu3_6
      ((u3r .x12 d!).trans ((u2r .x12 d!).trans ((u1r .x12 d!).trans h12)))
      o! o! (by have := hmono 3 (3 + cnt) o!; rw [hst3] at this; rw [hst2]; omega)
  let pS := ch23SetupBlk.res.pc.eval u4 + ((pcC + W 52) - 0x1000#64)
  let u5 := ch23SetupBlk.res.st.toState u4 pS
  have hrS : SS im u4 3 3 u5 := sRun ch23SetupBlk rfl (cSub hcC 13 3 d!) u4 u4p trivial
  have u5p : u5.pc = pcC + W 64 := rel_pc pcC 13 3
  have hu5_mem : ∀ q, u5.getMem q = u4.getMem q := sMem rfl u4 pS
  have u5r : RP [.x13, .x14] u4 u5 := sReg rfl u4 pS
  have hu5_pres_s : RP ch23Clob s u5 :=
    (u1r.mono d!).trans
      ((u2r.mono d!).trans
        ((u3r.mono d!).trans
          ((u4r.mono d!).trans (u5r.mono d!) ih! ih!)
          ih! ih!) ih! ih!) ih! ih!
  have hu5_19 : u5.getReg .x19 = s.getReg .x1 :=
    (u5r .x19 d!).trans ((u4r .x19 d!).trans ((u3r .x19 d!).trans
      ((u2r .x19 d!).trans hu1_19)))
  have hu5_18 : u5.getReg .x18 = W cnt :=
    (u5r .x18 d!).trans ((u4r .x18 d!).trans ((u3r .x18 d!).trans
      ((u2r .x18 d!).trans ((u1r .x18 d!).trans h18))))
  have hu5_12 : u5.getReg .x12 = W W0 := (hu5_pres_s .x12 d!).trans h12
  have hu5_10 : u5.getReg .x10 = W (dst + 8 * chainStart W0 2) :=
    (u5r .x10 d!).trans ((u4r .x10 d!).trans hu3_10)
  have hu5_11 : u5.getReg .x11 = W (dst + 8 * chainStart W0 3) := by
    rw [u5r .x11 d!, hu4_11, hst3, hst2]; exact congrArg W o!
  have hu4_12 : u4.getReg .x12 = W W0 :=
    (u4r .x12 d!).trans ((u3r .x12 d!).trans ((u2r .x12 d!).trans ((u1r .x12 d!).trans h12)))
  have hu5_13 : u5.getReg .x13 = W (chainSpan W0 2) := by
    simp only [u5, SymState.toState_getReg, ch23SetupBlk.res, RegFile.get, E.eval, hu4_12, hspan2]
  have hu5_14 : u5.getReg .x14 = W (dpDegree w p 2) := by
    simp only [u5, SymState.toState_getReg, ch23SetupBlk.res, RegFile.get, E.eval, BinOp.eval, hu4_12, hdeg 2 o!]
    rw [W_sub1 o! o!, W_shl1 o!]
  have hst3_le : chainStart W0 3 ≤ chainStart W0 (3 + cnt) := hmono 3 (3 + cnt) o!
  have u5m : MEO [(dst, dst + 8 * chainStart W0 3)] s u5 := by
    have m1 : MEO [(dst, dst + 8 * chainStart W0 2)] s u3 := fun q hq =>
      (hu3_mem q).trans ((u2m q (by rwa [hst2] at hq)).trans (hu1_mem q))
    have m2 : MEO [(dst + 8 * chainStart W0 2, dst + 8 * chainStart W0 3)] u3 u5 := fun q hq =>
      (hu5_mem q).trans (u4m q (by simpa only [show dst + 8 * chainStart W0 2 + 8 * W0 = dst + 8 * chainStart W0 3 by rw [hst3, hst2]; omega] using hq))
    exact mTS m1 m2 o! (by rw [hst3, hst2]; omega)
  have hu5_rows : ∀ r ≤ 2, HR u5 w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r) := by
    intro r hr i hi; rw [hu5_mem]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · obtain rfl : i = 0 := by simpa [chainSpan] using hi
      simp only [hst0, Nat.mul_zero, Nat.add_zero, count_r0]
      exact (read_away u4m (by rw [hst3] at hst3_le; omega) (.inl (by rw [hst2]; omega))).trans
        ((hu3_mem _).trans (by simpa using hu2_w 0 o!))
    · rw [hspan1] at hi; rw [hst1, count_r1 hw (by rw [hconst 0 o!]; omega)]
      rw [show dst + 8 * 1 + 8 * i = dst + 8 * (1 + i) by omega]
      exact (read_away u4m (by rw [hst3] at hst3_le; omega) (.inl (by rw [hst2]; omega))).trans
        ((hu3_mem _).trans (hu2_w (1 + i) o!))
    · rw [hspan2] at hi
      rw [count_r2 hw (by rw [hconst 0 o!, hconst 1 o!]) (by rw [hconst 1 o!]; exact hi)]
      simpa only [show 1 + i = i + 1 by omega] using hu4_w i hi
  have hloop : ∀ (rem j : Nat) (v : MS), 1 ≤ rem → j + rem = cnt →
      v.pc = pcC + W 64 →
      v.getReg .x10 = W (dst + 8 * chainStart W0 (2 + j)) →
      v.getReg .x11 = W (dst + 8 * chainStart W0 (3 + j)) →
      v.getReg .x12 = W W0 → v.getReg .x13 = W (chainSpan W0 (2 + j)) →
      v.getReg .x14 = W (dpDegree w p (2 + j)) → v.getReg .x18 = W rem →
      (∀ r ≤ 2 + j, HR v w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) →
      ∃ t, SS im v (dcC W0 cnt - dcC W0 j)
          (dcC W0 cnt - dcC W0 j) t ∧
        t.pc = pcC + W 88 ∧ RP ch23LoopClob v t ∧
        t.getReg .x10 = W (dst + 8 * chainStart W0 (2 + cnt)) ∧
        t.getReg .x11 = W (dst + 8 * chainStart W0 (3 + cnt)) ∧
        t.getReg .x12 = W W0 ∧ t.getReg .x13 = W (chainSpan W0 (2 + cnt)) ∧
        t.getReg .x14 = W (dpDegree w p (2 + cnt)) ∧
        (∀ r ≤ 2 + cnt, HR t w p r (dst + 8 * chainStart W0 r) (chainSpan W0 r)) ∧
        MEO [(dst + 8 * chainStart W0 (3 + j), dst + 8 * chainStart W0 (3 + cnt))] v t := by
    intro rem; induction rem with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro j v _ hjr vpc v10 v11 v12 v13 v14 v18 vrows
      let pP := ch23PreBlk.res.pc.eval v + ((pcC + W 64) - 0x1000#64)
      let w1 := ch23PreBlk.res.st.toState v pP
      have hrP : SS im v 3 3 w1 := sRun ch23PreBlk rfl (cSub hcC 16 3 d!) v vpc trivial
      have hw1_pc : w1.pc = pcC + W 76 := rel_pc pcC 16 3
      have hw1_mem : ∀ q, w1.getMem q = v.getMem q := sMem rfl v pP
      have hw1_pres : RP [.x15] v w1 := sReg rfl v pP
      have hsp_le : chainSpan W0 (3 + j) ≤ chainStart W0 (3 + cnt) := by
        have hm4 := hmono (4 + j) (3 + cnt) o!
        have hst4 : chainStart W0 (4 + j) = chainStart W0 (3 + j) + chainSpan W0 (3 + j) := cStS W0 3 j
        omega
      have hdeg_lt : (2 + j) * (W0 - 1) + W0 + 1 < 2 ^ 64 := by
        have hsp_def := cSp2 W0 (3 + j) o!
        have heq : (3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1) := by ring
        omega
      have hw1_15 : w1.getReg .x15 = W (chainSpan W0 (3 + j)) := by
        simp only [w1, SymState.toState_getReg, ch23PreBlk.res, RegFile.get, E.eval, BinOp.eval,
          v14, v12, hdeg (2 + j) o!]
        rw [W_add, W_add, W_shr1 o!, cSp2 W0 (3 + j) o!]
        apply congrArg W
        have heq : (3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1) := by ring
        omega
      have hfCall : fetch im w1 = some (.base (.JAL .x1 2096968#21)) := by
        rw [fAt hcC 19 0xf49ff0ef#32 rfl w1 hw1_pc]; rfl
      have hrCall := sjS hfCall
      let w2 := jSt! w1 2096968#21
      have hw2_pc : w2.pc = 0x2d44#64 := by
        change w1.pc + sE21 2096968#21 = 0x2d44#64; rw [hw1_pc]; decide
      have hw2_ra : w2.getReg .x1 = pcC + W 80 := by rw [jal_getReg_eq d!, hw1_pc]; decide
      have hw2_reg : ∀ x, x ≠ .x1 → w2.getReg x = w1.getReg x := fun x hx => jal_getReg_ne hx
      have hspan_ge : W0 ≤ chainSpan W0 (2 + j) := by
        rw [cSp2 W0 (2 + j) o!]
        have : 2 * (W0 - 1) ≤ (2 + j) * (W0 - 1) := Nat.mul_le_mul_right _ o!
        omega
      have hspan_lt : W0 < chainSpan W0 (3 + j) := by
        rw [cSp2 W0 (3 + j) o!]
        have : 3 * (W0 - 1) ≤ (3 + j) * (W0 - 1) := Nat.mul_le_mul_right _ o!
        omega
      have hspan_leD : chainSpan W0 (3 + j) ≤ dpDegree w p (2 + j) := by
        rw [cSp2 W0 (3 + j) o!, hdeg (2 + j) o!]
        have : (3 + j) * (W0 - 1) = (2 + j) * (W0 - 1) + (W0 - 1) := by ring
        have h2 : (W0 - 1) + 2 ≤ (2 + j) * (W0 - 1) := by
          have := Nat.mul_le_mul_right (W0 - 1) (show 2 ≤ 2 + j by omega)
          omega
        omega
      have hhl : dpDegree w p (2 + j) < 2 * chainSpan W0 (2 + j) := by
        rw [cSp2 W0 (2 + j) o!, hdeg (2 + j) o!]; omega
      have hW_eq : widthAt w p (2 + j) = W0 := hconst (2 + j) o!
      have hst_next : chainStart W0 (4 + j) = chainStart W0 (3 + j) + chainSpan W0 (3 + j) :=
        cStS W0 3 j
      have hst_prev : chainStart W0 (3 + j) = chainStart W0 (2 + j) + chainSpan W0 (2 + j) :=
        cStS W0 2 j
      obtain ⟨w3, hrRow, hw3_pc, hw3_pres, hw3_10, hw3_11, hw3_12, hw3_13, hw3_14, _, hw3_row, hw3_m⟩ :=
        drRun hcR (w := w) (p := p) (k := 2 + j)
          (src := dst + 8 * chainStart W0 (2 + j)) (dst := dst + 8 * chainStart W0 (3 + j))
          (L := chainSpan W0 (2 + j)) (S := chainSpan W0 (3 + j)) (s := w2)
          hw hhl (by rw [hW_eq]; exact hspan_ge) (by rw [hW_eq]; exact hspan_lt) hspan_leD hw2_pc
          ((hw2_reg .x10 d!).trans ((hw1_pres .x10 d!).trans v10))
          ((hw2_reg .x11 d!).trans ((hw1_pres .x11 d!).trans v11))
          (by rw [hW_eq]; exact (hw2_reg .x12 d!).trans ((hw1_pres .x12 d!).trans v12))
          ((hw2_reg .x13 d!).trans ((hw1_pres .x13 d!).trans v13))
          ((hw2_reg .x14 d!).trans ((hw1_pres .x14 d!).trans v14))
          ((hw2_reg .x15 d!).trans hw1_15)
          (fun i hi => by change w1.getMem _ = _; rw [hw1_mem]; exact vrows (2 + j) le_rfl i hi)
          o! o!
          (by have := hmono (3 + j) (3 + cnt) o!; omega)
          (by have := hmono (4 + j) (3 + cnt) o!; omega)
          (.inl o!) o! o!
      have hw3_pc' : w3.pc = pcC + W 80 := by rw [hw3_pc, hw2_ra]; decide
      have hw3_18 : w3.getReg .x18 = W (r + 1) :=
        (hw3_pres .x18 d!).trans ((hw2_reg .x18 d!).trans ((hw1_pres .x18 d!).trans v18))
      let pPo := ch23PostBlk.res.pc.eval w3 + ((pcC + W 80) - 0x1000#64)
      let w4 := ch23PostBlk.res.st.toState w3 pPo
      have hrPo : SS im w3 2 2 w4 := sRun ch23PostBlk rfl (cSub hcC 20 2 d!) w3 hw3_pc' trivial
      have hw4_mem : ∀ q, w4.getMem q = w3.getMem q := sMem rfl w3 pPo
      have hw4_pres : RP [.x18] w3 w4 := sReg rfl w3 pPo
      have hw4_18 : w4.getReg .x18 = W r := by
        simp only [w4, SymState.toState_getReg, ch23PostBlk.res, RegFile.get, E.eval, BinOp.eval, hw3_18]
        rw [W_sub1 o! o!]; exact congrArg W o!
      have hw4_pc : w4.pc = if r = 0 then pcC + W 88 else pcC + W 64 := by
        dsimp only [w4, SymState.toState_pc, pPo]
        simp only [ch23PostBlk.res, E.eval, BinOp.eval, CmpOp.eval, hw3_18]
        rw [W_sub1 o! o!, show r + 1 - 1 = r by omega,
          show (0#64 : Word) = W 0 from rfl, W_bne_iff o! d!]
        by_cases hr0 : r = 0
        · rw [decide_eq_false o!, if_neg d!, if_pos hr0]; simpa only [show 4 * (20 + 2) = 88 from rfl] using rel_pc pcC 20 2
        · rw [decide_eq_true o!, if_pos rfl, if_neg hr0]
          change (0xff0#64 : Word) + (pcC + W 80 - 0x1000#64) = pcC + W 64; bv_omega
      have hw4_m : MEO [(dst + 8 * chainStart W0 (3 + j), dst + 8 * chainStart W0 (4 + j))] v w4 := fun q hq => by
        rw [hw4_mem]; exact (hw3_m q (by simpa only [show dst + 8 * chainStart W0 (3 + j) + 8 * chainSpan W0 (3 + j) = dst + 8 * chainStart W0 (4 + j) by omega] using hq)).trans (hw1_mem q)
      have hw4_rows : ∀ rr ≤ 3 + j, HR w4 w p rr (dst + 8 * chainStart W0 rr) (chainSpan W0 rr) := by
        intro rr hrr
        by_cases hlast : rr = 3 + j
        · subst hlast; exact fun i hi => (hw4_mem _).trans (by simpa only [show 2 + j + 1 = 3 + j by omega] using hw3_row i hi)
        · exact (vrows rr o!).keep hw4_m
            (by have := hmono (rr + 1) (3 + cnt) o!; simp only [chainStart] at this; omega)
            (.inl (by have := hmono (rr + 1) (3 + j) o!; simp only [chainStart] at this; omega))
      have hw4_pres_v : RP ch23LoopClob v w4 :=
        (hw1_pres.mono d!).trans
          ((RegsPreserved.mono (xs := [.x1]) (ys := ch23LoopClob) (fun x hx => hw2_reg x (fun h => hx (by simp [h]))) d!).trans
            ((hw3_pres.mono d!).trans (hw4_pres.mono d!) ih! ih!)
            ih! ih!) ih! ih!
      have hstep_cost : dcC W0 (j + 1) = dcC W0 j + 3 + 1 + dpRow27Cost W0 (chainSpan W0 (2 + j)) (chainSpan W0 (3 + j)) + 2 := by
        change dcC W0 j + 3 + 1 + dpRow27Cost W0 (chainSpan W0 (j + 2)) (chainSpan W0 (j + 2 + 1)) + 2 = _
        rw [show j + 2 = 2 + j by omega, show (2 + j) + 1 = 3 + j by omega]
      have hcost_mono : ∀ a b, a ≤ b → dcC W0 a ≤ dcC W0 b := by
        intro a b hab; induction hab with | refl => exact le_rfl | step _ ih => change dcC W0 a ≤ dcC W0 _ + 3 + 1 + _ + 2; omega
      cases r with
      | zero =>
        rw [if_pos rfl] at hw4_pc; have hjc : j + 1 = cnt := by omega
        refine ⟨w4, ssE (((hrP.trans hrCall).trans hrRow).trans hrPo)
          (by rw [← hjc, hstep_cost, hW_eq]; omega) (by rw [← hjc, hstep_cost, hW_eq]; omega),
          hw4_pc, hw4_pres_v,
          by rw [hw4_pres .x10 d!, hw3_10]; exact congrArg (fun n => W (dst + 8 * chainStart W0 n)) o!,
          by rw [hw4_pres .x11 d!, hw3_11, show 3 + cnt = 4 + j by omega]; exact congrArg W o!,
          by rw [hw4_pres .x12 d!, hw3_12, hW_eq],
          by rw [hw4_pres .x13 d!, hw3_13]; exact congrArg (fun n => W (chainSpan W0 n)) o!,
          by rw [hw4_pres .x14 d!, hw3_14]; exact congrArg (fun n => W (dpDegree w p n)) o!,
          by simpa only [show 2 + cnt = 3 + j by omega] using hw4_rows,
          by simpa only [show 3 + cnt = 4 + j by omega] using hw4_m⟩
      | succ r' =>
        rw [if_neg (Nat.succ_ne_zero r')] at hw4_pc
        obtain ⟨t, hrt, htpc, htpres, ht10, ht11, ht12, ht13, ht14, htrows, htm⟩ :=
          ih (j + 1) w4 o! o! hw4_pc
            (by rw [hw4_pres .x10 d!, hw3_10]; exact congrArg (fun n => W (dst + 8 * chainStart W0 n)) o!)
            (by rw [hw4_pres .x11 d!, hw3_11, show 3 + (j + 1) = 4 + j by omega]; exact congrArg W o!)
            (by rw [hw4_pres .x12 d!, hw3_12, hW_eq])
            (by rw [hw4_pres .x13 d!, hw3_13]; exact congrArg (fun n => W (chainSpan W0 n)) o!)
            (by rw [hw4_pres .x14 d!, hw3_14]; exact congrArg (fun n => W (dpDegree w p n)) o!)
            hw4_18 (by simpa only [show 2 + (j + 1) = 3 + j by omega] using hw4_rows)
        refine ⟨t, ssE ((((hrP.trans hrCall).trans hrRow).trans hrPo).trans hrt)
          (by have := hcost_mono (j + 1) cnt o!; rw [hstep_cost, hW_eq]; omega)
          (by have := hcost_mono (j + 1) cnt o!; rw [hstep_cost, hW_eq]; omega),
          htpc, hw4_pres_v.trans htpres ih! ih!,
          ht10, ht11, ht12, ht13, ht14, htrows,
          mTS hw4_m (by simpa only [show 3 + (j + 1) = 4 + j by omega] using htm)
            (by have := hmono (3 + j) (4 + j) o!; omega)
            (by have := hmono (4 + j) (3 + cnt) o!; omega)⟩
  obtain ⟨u6, hrL, u6p, u6r, hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows, u6m⟩ :=
    hloop cnt 0 u5 hcnt (Nat.zero_add cnt) u5p hu5_10 hu5_11 hu5_12 hu5_13 hu5_14 hu5_18 hu5_rows
  have hfRet : fetch im u6 = some (.base (.JALR .x0 .x19 0#12)) := by
    rw [fAt hcC 22 0x00098067#32 rfl u6 u6p]; rfl
  have hrRet := step_jalr0_safe hfRet
  have hu6_19 : u6.getReg .x19 = s.getReg .x1 := (u6r .x19 d!).trans hu5_19
  have hbase_cost : 4 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + (dcC W0 cnt - dcC W0 0) + 1 = dcC W0 cnt := by
    have h0 : ∀ n, dcC W0 0 ≤ dcC W0 n := fun n => by
      induction n with | zero => exact le_rfl | succ c ih => change dcC W0 0 ≤ dcC W0 c + 3 + 1 + _ + 2; omega
    have h0c := h0 cnt; have hdef0 : dcC W0 0 = 4 + 4 * ((W0 - 1) / 2 + 2) + 1 + 4 * W0 + 3 + 1 := rfl; omega
  refine ⟨u6.setPC (u6.getReg .x19 &&& ~~~1#64),
    ssE ((((((hrH.trans hrF1).trans hrM).trans hrRm).trans hrS).trans hrL).trans hrRet)
      o! o!, by rw [hu6_19]; rfl,
    hu5_pres_s.trans (u6r.mono d!) ih! ih!,
    hu6_10, hu6_11, hu6_12, hu6_13, hu6_14, hu6_rows,
    mTS u5m u6m o! (by have := hmono 3 (3 + cnt) o!; omega)⟩
theorem dRlc (a : Nat) (ws : List Nat) :
    (dpRows (a :: ws)).getLastD [] = dpRow a ((dpRows ws).getLastD []) := by
  rw [dpRows, List.getLastD_concat]
theorem dataAt_dpPack {t : MS} {w p N base : Nat} (hw : 1 < w)
    (h : ∀ r ≤ N, HR t w p r (base + 8 * dpStart w p r) (dpSpan w p r)) :
    DA (dpPack w p (WDp.widths w p N)) base t := by
  induction N with
  | zero =>
    have hw0 : WDp.widths w p 0 = [] := by simp [WDp.widths]
    rw [hw0]
    have h0 := DpBoot.emit_segment (s := t) (w := w) (p := p) (k := 0) (a := base) hw
      (fun i hi => by simpa [dpStart] using h 0 le_rfl i hi)
    simpa [DpBoot.segment, DpBoot.last, hw0, dpPack, dpRows] using h0
  | succ k ih =>
    rw [WDp.widths_succ, dpPack]
    have hprev := ih (fun r hr => h r o!)
    have hseg : DA (DpBoot.segment w p (k + 1)) (base + 8 * dpStart w p (k + 1)) t :=
      DpBoot.emit_segment hw (h (k + 1) le_rfl)
    have hseg_eq : DpBoot.segment w p (k + 1) =
        wordsLE ((dpRow (widthAt w p k) ((dpRows (WDp.widths w p k)).getLastD [])).take
          (dpSpan w p ((WDp.widths w p k).length + 1))) := by
      simp only [DpBoot.segment, DpBoot.last, WDp.widths_succ, dRlc, WDp.widths_length]
    rw [← hseg_eq]
    refine jD hprev hseg (by rw [dpPack_length, WDp.widths_length]) (by rw [dpPack_length]; omega)
theorem dataAt_pd_chunk {t : MS} {p k n addr : Nat}
    (hhr : HR t 54 p k addr n)
    (h444 : ∀ x < n, 444 ≤ x → dpDegree 54 p k - x < 444)
    (hdeg : ∀ x < n, x ≤ dpDegree 54 p k) :
    DA (PairedDisk.chunk (p, k, n)) addr t := by
  unfold PairedDisk.chunk; apply data_words; intro i hi; rw [PairedDisk.cells_length] at hi
  have hw54 : 1 < 54 := by decide
  have hlast := WDp.last_row hw54 p k
  have hwd : PairedDisk.widths 54 p k = WDp.widths 54 p k := rfl
  simp only [PairedDisk.cells, List.getElem_map, List.getElem_range, hwd]
  by_cases hlt : i < 444
  · rw [if_pos hlt, List.getD_eq_getElem _ _ (by rw [hlast.1]; exact hlt), hlast.2 i (by rw [hlast.1]; exact hlt)]; exact hhr i hi
  · have hge : 444 ≤ i := Nat.le_of_not_lt hlt; have href_lt : dpDegree 54 p k - i < 444 := h444 i hi hge
    rw [if_neg hlt, List.getD_eq_getElem _ _ (by rw [hlast.1]; exact href_lt),
      hlast.2 _ (by rw [hlast.1]; exact href_lt), ← WDp.count_reflect hw54 p k i (hdeg i hi)]
    exact hhr i hi
theorem count_54_eq {r : Nat} (hr : r ≤ 8) (x : Nat) : WDp.count 54 10 r x = WDp.count 54 8 r x := by
  unfold WDp.count; rw [show r - 10 = 0 by omega, show r - 8 = 0 by omega]
theorem pd_spec_split :
    pdB =
      (PairedDisk.spec.take 12).flatMap PairedDisk.chunk ++
      ((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk ++
      PairedDisk.chunk (8, 9, 396) ++ PairedDisk.chunk (8, 9, 239) ++ PairedDisk.chunk (8, 10, 449) := by
  unfold pdB PairedDisk.block PairedDisk.spec
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
theorem pdS0 {t : MS}
    (hch : ∀ r ≤ 9, HR t 54 0 r (0xfea4e0 + 8 * chainStart 53 r) (chainSpan 53 r))
    (h10 : HR t 54 0 10 (0xfea4e0 + 8 * 1180) 439) (h11 : HR t 54 0 11 (0xfea4e0 + 8 * 1619) 449) :
    DA ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 t := by
  have hc : ∀ (r : Nat) (hr : r ≤ 9), DA (PairedDisk.chunk (0, r, chainSpan 53 r)) (0xfea4e0 + 8 * chainStart 53 r) t := by
    intro r hr; exact dataAt_pd_chunk (hch r hr)
      (fun x hx h444 => by
        have hlt : chainSpan 53 r ≤ 235 := by interval_cases r <;> decide
        omega)
      (fun x hx => by interval_cases r <;> (simp only [chainSpan, dpDegree] at hx ⊢; omega))
  have hc10 : DA (PairedDisk.chunk (0, 10, 439)) (0xfea4e0 + 8 * 1180) t :=
    dataAt_pd_chunk h10 (fun x hx h444 => by omega) (fun x hx => by simp [dpDegree]; omega)
  have hc11 : DA (PairedDisk.chunk (0, 11, 449)) (0xfea4e0 + 8 * 1619) t :=
    dataAt_pd_chunk h11 (fun x hx h444 => by simp [dpDegree]; omega) (fun x hx => by simp [dpDegree]; omega)
  have hlen : ∀ p k n, (PairedDisk.chunk (p, k, n)).length = 8 * n := fun p k n => by
    rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; exact Nat.mul_comm n 8
  unfold PairedDisk.spec
  simp only [List.take_succ_cons, List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine jD (hc 0 d!) (jD (hc 1 d!) (jD (hc 2 d!)
    (jD (hc 3 d!) (jD (hc 4 d!) (jD (hc 5 d!)
    (jD (hc 6 d!) (jD (hc 7 d!) (jD (hc 8 d!)
    (jD (hc 9 d!) (jD hc10 hc11
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen)
theorem pdS1a {t : MS}
    (hch : ∀ r ≤ 8, HR t 54 8 r (0xfee580 + 8 * chainStart 54 r) (chainSpan 54 r)) :
    DA (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 t := by
  have hc : ∀ (r : Nat) (hr : r ≤ 8), DA (PairedDisk.chunk (8, r, chainSpan 54 r)) (0xfee580 + 8 * chainStart 54 r) t := by
    intro r hr; exact dataAt_pd_chunk (hch r hr)
      (fun x hx h444 => by
        have hlt : chainSpan 54 r ≤ 213 := by interval_cases r <;> decide
        omega)
      (fun x hx => by interval_cases r <;> (simp only [chainSpan, dpDegree] at hx ⊢; omega))
  have hlen : ∀ p k n, (PairedDisk.chunk (p, k, n)).length = 8 * n := fun p k n => by
    rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; exact Nat.mul_comm n 8
  unfold PairedDisk.spec
  simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine jD (hc 0 d!) (jD (hc 1 d!) (jD (hc 2 d!)
    (jD (hc 3 d!) (jD (hc 4 d!) (jD (hc 5 d!)
    (jD (hc 6 d!) (jD (hc 7 d!) (hc 8 d!)
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen))
      (hl! hlen) (hl! hlen)
theorem dp43D {t : MS}
    (hch : ∀ r ≤ 10, HR t 43 11 r (0xff4a40 + 8 * chainStart 43 r) (chainSpan 43 r))
    (h11 : HR t 43 11 11 (0xff4a40 + 8 * 1166) 399) :
    DA (dpBytes 43 0 11) 0xff4a40 t := by
  have heq : dpBytes 43 0 11 = dpPack 43 11 (WDp.widths 43 11 11) := rfl; rw [heq]
  apply dataAt_dpPack d!; intro r hr
  by_cases h10 : r ≤ 10
  · have hs : dpStart 43 11 r = chainStart 43 r := by interval_cases r <;> decide
    have hp : dpSpan 43 11 r = chainSpan 43 r := by interval_cases r <;> decide
    rw [hs, hp]; exact hch r h10
  · obtain rfl : r = 11 := by omega
    exact h11
theorem midD {t : MS}
    (h10 : HR t 43 9 10 0xff7b28 210) (h11 : HR t 43 9 11 0xff81b8 399) :
    DA DpBoot.middle 0xff7b28 t := by
  rw [DpBoot.tail_start]
  have hchk : DpBoot.chunks 43 9 9 2 = DpBoot.segment 43 9 10 ++ DpBoot.segment 43 9 11 := by simp [DpBoot.chunks]
  rw [hchk]
  exact jD (DpBoot.emit_segment d! h10) (DpBoot.emit_segment d! h11)
    (by rw [DpBoot.segment_length d!]; decide) (by rw [DpBoot.segment_length d!]; decide)
theorem dp54D {t : MS}
    (hch : ∀ r ≤ 9, HR t 54 10 r (0xff8e30 + 8 * chainStart 54 r) (chainSpan 54 r))
    (h10 : HR t 54 10 10 (0xff8e30 + 8 * 1200) 444) (h11 : HR t 54 10 11 (0xff8e30 + 8 * 1644) 444) :
    DA (dpBytes 54 1 11) 0xff8e30 t := by
  have heq : dpBytes 54 1 11 = dpPack 54 10 (WDp.widths 54 10 11) := rfl; rw [heq]
  apply dataAt_dpPack d!; intro r hr
  by_cases h9 : r ≤ 9
  · have hs : dpStart 54 10 r = chainStart 54 r := by interval_cases r <;> decide
    have hp : dpSpan 54 10 r = chainSpan 54 r := by interval_cases r <;> decide
    rw [hs, hp]; exact hch r h9
  · rcases (show r = 10 ∨ r = 11 by omega) with rfl | rfl
    · exact h10
    · exact h11
def baCd : L32 := [
  0x00ff55b7#32, 0xa4058593#32, 0x02b00613#32, 0x00800913#32, 0x62c000ef#32, 0x18f00793#32, 0x5b8000ef#32, 0x00ff6537#32,
  0x22850513#32, 0x02a00613#32, 0x0be00693#32, 0x17a00713#32, 0x0d200793#32, 0x59c000ef#32, 0x18f00793#32, 0x594000ef#32,
  0x03600613#32, 0x00700913#32, 0x5f4000ef#32, 0x1bc00793#32, 0x580000ef#32, 0x03500613#32, 0x578000ef#32, 0x00fea5b7#32,
  0x4e058593#32, 0x00700913#32, 0x5d4000ef#32, 0x1b700793#32, 0x560000ef#32, 0x1c100793#32, 0x558000ef#32, 0x00ff9537#32,
  0xe3050513#32, 0x3c100613#32, 0x3ec000ef#32, 0x95858513#32, 0x03500613#32, 0x0d500693#32, 0x1a800713#32, 0x18c00793#32,
  0x530000ef#32, 0x00050a93#32, 0x0ef00613#32, 0x3c8000ef#32, 0x000a8513#32, 0x03500613#32, 0x18c00693#32, 0x1dc00713#32,
  0x1c100793#32, 0x50c000ef#32]
abbrev C0 : L32 := baCd.take 4
abbrev C1 : L32 := (baCd.drop 5).take 1
abbrev C2 : L32 := (baCd.drop 7).take 6
abbrev C3 : L32 := (baCd.drop 14).take 1
abbrev C4 : L32 := (baCd.drop 16).take 2
abbrev C5 : L32 := (baCd.drop 19).take 1
abbrev C6 : L32 := (baCd.drop 21).take 1
abbrev C7 : L32 := (baCd.drop 23).take 3
abbrev C8 : L32 := (baCd.drop 27).take 1
abbrev C9 : L32 := (baCd.drop 29).take 1
abbrev C10 : L32 := (baCd.drop 31).take 3
abbrev C11 : L32 := (baCd.drop 35).take 5
abbrev C12 : L32 := (baCd.drop 41).take 2
abbrev C13 : L32 := (baCd.drop 44).take 5
shrincs_block B0 := symRun {} C0 0x1000#64 4
shrincs_block B1 := symRun {} C1 0x1000#64 1
shrincs_block B2 := symRun {} C2 0x1000#64 6
shrincs_block B3 := symRun {} C3 0x1000#64 1
shrincs_block B4 := symRun {} C4 0x1000#64 2
shrincs_block B5 := symRun {} C5 0x1000#64 1
shrincs_block B6 := symRun {} C6 0x1000#64 1
shrincs_block B7 := symRun {} C7 0x1000#64 3
shrincs_block B8 := symRun {} C8 0x1000#64 1
shrincs_block B9 := symRun {} C9 0x1000#64 1
shrincs_block B10 := symRun {} C10 0x1000#64 3
shrincs_block B11 := symRun {} C11 0x1000#64 5
shrincs_block B12 := symRun {} C12 0x1000#64 2
shrincs_block B13 := symRun {} C13 0x1000#64 5
theorem gSl (idx len : Nat) (xs : L32)
    (heq : (bWs.drop (idx - BOOT_WORD_OFF)).take len = xs)
    (hlo : BOOT_WORD_OFF ≤ idx) (hhi : idx + len ≤ BOOT_WORD_OFF + BOOT_CODE_LEN) :
    CodeAt sGI (W (0x1000 + 4 * idx)) xs := by
  have hto : (W (0x1000 + 4 * idx)).toNat = 0x1000 + 4 * idx :=
    bvN (by unfold BOOT_WORD_OFF BOOT_CODE_LEN at hhi; omega)
  have hsub : (signGuestCode.drop idx).take len = xs := by
    rw [← heq, ← bWsE, List.drop_take, List.drop_drop, List.take_take,
      show BOOT_WORD_OFF + (idx - BOOT_WORD_OFF) = idx by omega,
      show min len (BOOT_CODE_LEN - (idx - BOOT_WORD_OFF)) = len by omega]
  refine ⟨by rw [hto]; omega, by rw [hto]; omega,
    by rw [← hsub, List.length_take, List.length_drop, signGuestCode_len]; unfold BOOT_WORD_OFF BOOT_CODE_LEN at hhi; omega, ?_⟩
  refine ⟨signGuestCode.drop (idx + len), ?_⟩
  change xs ++ signGuestCode.drop (idx + len) = signGuestCode.drop (((W (0x1000 + 4 * idx)).toNat - 0x1000) / 4)
  rw [hto, show (0x1000 + 4 * idx - 0x1000) / 4 = idx by omega, ← hsub]
  simpa [List.drop_drop] using List.take_append_drop len (signGuestCode.drop idx)
theorem hcCg : CodeAt sGI 0x2be8#64 copyWordsCode :=
  gSl 1786 8 copyWordsCode (dk!) d! d!
theorem hcRg : CodeAt sGI 0x2d44#64 drCd :=
  gSl 1873 27 drCd (dk!) d! d!
theorem hcChg : CodeAt sGI 0x2db0#64 dcCd :=
  gSl 1900 23 dcCd (dk!) d! d!
theorem hcBg : CodeAt sGI 0x2774#64 baCd :=
  gSl 1501 50 baCd (dk!) d! d!
local macro "jFt!" hc:term:max idx:num u:term:max hpc:term:max "(" w:term "," imm:term ")" : term =>
  `(sjS (show fetch sGI $u = some (.base (.JAL .x1 $imm)) by rw [fAt $hc $idx $w rfl $u $hpc]; rfl))
theorem buildAllDp50_run_safe {s : MS} (hpc : s.pc = 0x2774#64) :
    ∃ t k, k ≤ 125000 ∧ SS sGI s k k t ∧
      t.pc = 0x283c#64 ∧ t.getReg .x27 = s.getReg .x27 ∧
      DA dT 0xff4a40 t ∧ DA pdB 0xfea4e0 t ∧
      MEO [(0xff4a40, 0xffcf70), (0xfea4e0, 0xff2568)] s t := by
  have hm := mem24
  have hcCopy := hcCg; have hcRow := hcRg; have hcChain := hcChg; have hcB := hcBg
  set pcB : Word := 0x2774#64
  have hr0 := sRun B0 rfl (by simpa [C0] using cSub hcB 0 4 d!) s hpc trivial
  let u0 := bSt! B0.res s (pcB)
  have u0p : u0.pc = pcB + W 16 := rPc0 pcB 16
  have u0m : ∀ q, u0.getMem q = s.getMem q := sMem rfl s _
  have hu0_p : RP [.x11, .x12, .x18] s u0 := sReg rfl s _
  have hj0 := jFt! hcB 4 u0 u0p (0x62c000ef#32, 1580#21)
  let v0 := jSt! u0 1580#21
  obtain ⟨s1, hr1, s1p, s1r, hs1_10, hs1_11, hs1_12, hs1_13, hs1_14, s1w, s1m⟩ :=
    dcRun hcRow hcChain (w := 43) (p := 11) (W0 := 43) (cnt := 8) (dst := 0xff4a40) (s := v0)
      d! d! d! d! (fun j hj => by unfold widthAt; rw [if_pos o!])
      (jPc! u0 u0p (1580#21, 0x2db0#64))
      rfl rfl rfl d! d!
  have s1p' : s1.pc = pcB + W 20 := rPc! u0 s1p u0p (pcB + W 20)
  have hs1_27 : s1.getReg .x27 = s.getReg .x27 := (s1r .x27 d!).trans (hu0_p .x27 d!)
  have hr1a := sRun B1 rfl (cSub hcB 5 1 d!) s1 s1p' trivial
  let u1 := bSt! B1.res s1 ((pcB + W 20))
  have u1p : u1.pc = pcB + W 24 := rel_pc pcB 5 1
  have u1m : ∀ q, u1.getMem q = s1.getMem q := sMem rfl s1 _
  have u1r : RP [.x15] s1 u1 := sReg rfl s1 _
  have hj1 := jFt! hcB 6 u1 u1p (0x5b8000ef#32, 1464#21)
  let v1 := jSt! u1 1464#21
  obtain ⟨s2, hr2, s2p, s2r, _, hs2_11, _, _, _, _, s2o, s2m⟩ :=
    drRun hcRow (w := 43) (p := 11) (k := 10) (src := 0xff4a40 + 8 * chainStart 43 10)
      (dst := 0xff4a40 + 8 * 1166) (L := 211) (S := 399) (s := v1)
      d! d! d! d! d!
      (jPc! u1 u1p (1464#21, 0x2d44#64))
      ((u1r .x10 d!).trans hs1_10) ((u1r .x11 d!).trans hs1_11)
      ((u1r .x12 d!).trans hs1_12) ((u1r .x13 d!).trans hs1_13)
      ((u1r .x14 d!).trans hs1_14) rfl
      (fun i hi => (u1m _).trans (s1w 10 le_rfl i hi))
      d! d! d! d! (.inl d!)
  have s2p' : s2.pc = pcB + W 28 := rPc! u1 s2p u1p (pcB + W 28)
  have hs2_27 : s2.getReg .x27 = s.getReg .x27 := (s2r .x27 d!).trans ((u1r .x27 d!).trans hs1_27)
  have hs2_m_s : MEO [(0xff4a40, 0xff7b28)] s s2 :=
    mTS (fun q hq => (u1m q).trans ((s1m q hq).trans (u0m q))) s2m d! d!
  have hs2_dp43 : DA (dpBytes 43 0 11) 0xff4a40 s2 :=
    dp43D (fun r hr => (s1w r hr).keep (fun q hq => (s2m q hq).trans (u1m q))
      (ic! r) (.inl (ic! r))) s2o
  have hs2_row9 : HR s2 43 9 9 0xff6228 190 :=
    (s1w 9 d!).keep (fun q hq => (s2m q hq).trans (u1m q)) d! (.inl d!)
  have hr2a := sRun B2 rfl (cSub hcB 7 6 d!) s2 s2p' trivial
  let u2 := bSt! B2.res s2 ((pcB + W 28))
  have u2p : u2.pc = pcB + W 52 := rel_pc pcB 7 6
  have u2m : ∀ q, u2.getMem q = s2.getMem q := sMem rfl s2 _
  have u2r : RP [.x10, .x12, .x13, .x14, .x15] s2 u2 := sReg rfl s2 _
  have hj2 := jFt! hcB 13 u2 u2p (0x59c000ef#32, 1436#21)
  let v2 := jSt! u2 1436#21
  obtain ⟨s3, hr3, s3p, s3r, hs3_10, hs3_11, hs3_12, hs3_13, hs3_14, _, s3o, s3m⟩ :=
    drRun hcRow (w := 43) (p := 9) (k := 9) (src := 0xff6228) (dst := 0xff7b28) (L := 190) (S := 210) (s := v2)
      d! d! d! d! d!
      (jPc! u2 u2p (1436#21, 0x2d44#64))
      rfl ((u2r .x11 d!).trans hs2_11) rfl rfl rfl rfl
      (fun i hi => (u2m _).trans (hs2_row9 i hi))
      d! d! d! d! (.inl d!)
  have s3p' : s3.pc = pcB + W 56 := rPc! u2 s3p u2p (pcB + W 56)
  have hs3_27 : s3.getReg .x27 = s.getReg .x27 := (s3r .x27 d!).trans ((u2r .x27 d!).trans hs2_27)
  have hr3a := sRun B3 rfl (cSub hcB 14 1 d!) s3 s3p' trivial
  let u3 := bSt! B3.res s3 ((pcB + W 56))
  have u3p : u3.pc = pcB + W 60 := rel_pc pcB 14 1
  have u3m : ∀ q, u3.getMem q = s3.getMem q := sMem rfl s3 _
  have u3r : RP [.x15] s3 u3 := sReg rfl s3 _
  have hj3 := jFt! hcB 15 u3 u3p (0x594000ef#32, 1428#21)
  let v3 := jSt! u3 1428#21
  obtain ⟨s4, hr4, s4p, s4r, _, hs4_11, _, _, _, _, s4o, s4m⟩ :=
    drRun hcRow (w := 43) (p := 9) (k := 10) (src := 0xff7b28) (dst := 0xff81b8) (L := 210) (S := 399) (s := v3)
      d! d! d! d! d!
      (jPc! u3 u3p (1428#21, 0x2d44#64))
      ((u3r .x10 d!).trans hs3_10) ((u3r .x11 d!).trans hs3_11)
      ((u3r .x12 d!).trans hs3_12) ((u3r .x13 d!).trans hs3_13)
      ((u3r .x14 d!).trans hs3_14) rfl
      (fun i hi => (u3m _).trans (s3o i hi))
      d! d! d! d! (.inl d!)
  have s4p' : s4.pc = pcB + W 64 := rPc! u3 s4p u3p (pcB + W 64)
  have hs4_27 : s4.getReg .x27 = s.getReg .x27 := (s4r .x27 d!).trans ((u3r .x27 d!).trans hs3_27)
  have hs4_m_s2 : MEO [(0xff7b28, 0xff8e30)] s2 s4 :=
    mTS (fun q hq => (u3m q).trans ((s3m q hq).trans (u2m q))) s4m d! d!
  have hs4_mid : DA DpBoot.middle 0xff7b28 s4 :=
    midD (s3o.keep (fun q hq => (s4m q hq).trans (u3m q)) d! (.inl d!)) s4o
  have hr4a := sRun B4 rfl (cSub hcB 16 2 d!) s4 s4p' trivial
  let u4 := bSt! B4.res s4 ((pcB + W 64))
  have u4p : u4.pc = pcB + W 72 := rel_pc pcB 16 2
  have u4m : ∀ q, u4.getMem q = s4.getMem q := sMem rfl s4 _
  have u4r : RP [.x12, .x18] s4 u4 := sReg rfl s4 _
  have hj4 := jFt! hcB 18 u4 u4p (0x5f4000ef#32, 1524#21)
  let v4 := jSt! u4 1524#21
  obtain ⟨s5, hr5, s5p, s5r, hs5_10, hs5_11, hs5_12, hs5_13, hs5_14, s5w, s5m⟩ :=
    dcRun hcRow hcChain (w := 54) (p := 10) (W0 := 54) (cnt := 7) (dst := 0xff8e30) (s := v4)
      d! d! d! d! (fun j hj => by unfold widthAt; rw [if_pos o!])
      (jPc! u4 u4p (1524#21, 0x2db0#64))
      ((u4r .x11 d!).trans hs4_11) rfl rfl d! d!
  have s5p' : s5.pc = pcB + W 76 := rPc! u4 s5p u4p (pcB + W 76)
  have hs5_27 : s5.getReg .x27 = s.getReg .x27 := (s5r .x27 d!).trans ((u4r .x27 d!).trans hs4_27)
  have hr5a := sRun B5 rfl (cSub hcB 19 1 d!) s5 s5p' trivial
  let u5 := bSt! B5.res s5 ((pcB + W 76))
  have u5p : u5.pc = pcB + W 80 := rel_pc pcB 19 1
  have u5m : ∀ q, u5.getMem q = s5.getMem q := sMem rfl s5 _
  have u5r : RP [.x15] s5 u5 := sReg rfl s5 _
  have hj5 := jFt! hcB 20 u5 u5p (0x580000ef#32, 1408#21)
  let v5 := jSt! u5 1408#21
  obtain ⟨s6, hr6, s6p, s6r, hs6_10, hs6_11, _, hs6_13, hs6_14, hs6_15, s6o, s6m⟩ :=
    drRun hcRow (w := 54) (p := 10) (k := 9) (src := 0xff8e30 + 8 * 961)
      (dst := 0xff8e30 + 8 * 1200) (L := 239) (S := 444) (s := v5)
      d! d! d! d! d!
      (jPc! u5 u5p (1408#21, 0x2d44#64))
      ((u5r .x10 d!).trans hs5_10) ((u5r .x11 d!).trans hs5_11)
      ((u5r .x12 d!).trans hs5_12) ((u5r .x13 d!).trans hs5_13)
      ((u5r .x14 d!).trans hs5_14) rfl
      (fun i hi => (u5m _).trans (s5w 9 le_rfl i hi))
      d! d! d! d! (.inl d!)
  have s6p' : s6.pc = pcB + W 84 := rPc! u5 s6p u5p (pcB + W 84)
  have hs6_27 : s6.getReg .x27 = s.getReg .x27 := (s6r .x27 d!).trans ((u5r .x27 d!).trans hs5_27)
  have hr6a := sRun B6 rfl (cSub hcB 21 1 d!) s6 s6p' trivial
  let u6 := bSt! B6.res s6 ((pcB + W 84))
  have u6p : u6.pc = pcB + W 88 := rel_pc pcB 21 1
  have u6m : ∀ q, u6.getMem q = s6.getMem q := sMem rfl s6 _
  have u6r : RP [.x12] s6 u6 := sReg rfl s6 _
  have hj6 := jFt! hcB 22 u6 u6p (0x578000ef#32, 1400#21)
  let v6 := jSt! u6 1400#21
  obtain ⟨s7, hr7, s7p, s7r, _, _, hs7_12, _, _, _, s7o, s7m⟩ :=
    drRun hcRow (w := 54) (p := 10) (k := 10) (src := 0xff8e30 + 8 * 1200)
      (dst := 0xff8e30 + 8 * 1644) (L := 444) (S := 444) (s := v6)
      d! d! d! d! d!
      (jPc! u6 u6p (1400#21, 0x2d44#64))
      ((u6r .x10 d!).trans hs6_10) ((u6r .x11 d!).trans hs6_11)
      rfl ((u6r .x13 d!).trans hs6_13) ((u6r .x14 d!).trans hs6_14)
      ((u6r .x15 d!).trans hs6_15)
      (fun i hi => (u6m _).trans (s6o i hi))
      d! d! d! d! (.inl d!)
  have s7p' : s7.pc = pcB + W 92 := rPc! u6 s7p u6p (pcB + W 92)
  have hs7_27 : s7.getReg .x27 = s.getReg .x27 := (s7r .x27 d!).trans ((u6r .x27 d!).trans hs6_27)
  have hs7_m_s4 : MEO [(0xff8e30, 0xffcf70)] s4 s7 :=
    mTS (mTS (fun q hq => (u5m q).trans ((s5m q hq).trans (u4m q)))
      (fun q hq => (u6m q).trans (s6m q hq)) d! d!) s7m d! d!
  have hs7_m_s5 : MEO [(0xffb3b0, 0xffcf70)] s5 s7 :=
    mTS (fun q hq => (u6m q).trans ((s6m q hq).trans (u5m q))) s7m d! d!
  have hs7_m_s2 : MEO [(0xff7b28, 0xffcf70)] s2 s7 := mTS hs4_m_s2 hs7_m_s4 d! d!
  have hs7_m_s : MEO [(0xff4a40, 0xffcf70)] s s7 := mTS hs2_m_s hs7_m_s2 d! d!
  have hs7_dp54 : DA (dpBytes 54 1 11) 0xff8e30 s7 :=
    dp54D
      (fun r hr => (s5w r hr).keep hs7_m_s5 (ic! r) (.inl (ic! r)))
      (s6o.keep (fun q hq => (s7m q hq).trans (u6m q)) d! (.inl d!)) s7o
  have hs7_tables : DA dT 0xff4a40 s7 := by
    unfold dT DpBoot.tables
    have h43 : DA (dpBytes 43 0 11) 0xff4a40 s7 :=
      kD hs2_dp43 (fun a _ hi => hs7_m_s2 a (by simp; rw [DpBoot.plain_bytes] at hi; omega)) (by rw [DpBoot.plain_bytes]; decide)
    have hmid : DA DpBoot.middle 0xff7b28 s7 :=
      kD hs4_mid (fun a _ hi => hs7_m_s4 a (by simp; rw [DpBoot.middle_bytes] at hi; omega)) (by rw [DpBoot.middle_bytes]; decide)
    exact jD (jD h43 hmid (by rw [DpBoot.plain_bytes]) (by rw [DpBoot.plain_bytes]))
      hs7_dp54 (by rw [lLA, DpBoot.plain_bytes, DpBoot.middle_bytes])
      (by rw [lLA, DpBoot.plain_bytes, DpBoot.middle_bytes])
  have hs7_dp54_r8 : ∀ r ≤ 8, HR s7 54 10 r (0xff8e30 + 8 * chainStart 54 r) (chainSpan 54 r) :=
    fun r hr => (s5w r o!).keep hs7_m_s5 (ic! r) (.inl (ic! r))
  have hr7a := sRun B7 rfl (cSub hcB 23 3 d!) s7 s7p' trivial
  let u7 := bSt! B7.res s7 ((pcB + W 92))
  have u7p : u7.pc = pcB + W 104 := rel_pc pcB 23 3
  have u7m : ∀ q, u7.getMem q = s7.getMem q := sMem rfl s7 _
  have u7r : RP [.x11, .x18] s7 u7 := sReg rfl s7 _
  have hj7 := jFt! hcB 26 u7 u7p (0x5d4000ef#32, 1492#21)
  let v7 := jSt! u7 1492#21
  obtain ⟨s8, hr8, s8p, s8r, hs8_10, hs8_11, hs8_12, hs8_13, hs8_14, s8w, s8m⟩ :=
    dcRun hcRow hcChain (w := 54) (p := 0) (W0 := 53) (cnt := 7) (dst := 0xfea4e0) (s := v7)
      d! d! d! d! (fun j _ => by unfold widthAt; rfl)
      (jPc! u7 u7p (1492#21, 0x2db0#64))
      rfl ((u7r .x12 d!).trans hs7_12) rfl d! d!
  have s8p' : s8.pc = pcB + W 108 := rPc! u7 s8p u7p (pcB + W 108)
  have hs8_27 : s8.getReg .x27 = s.getReg .x27 := (s8r .x27 d!).trans ((u7r .x27 d!).trans hs7_27)
  have hr8a := sRun B8 rfl (cSub hcB 27 1 d!) s8 s8p' trivial
  let u8 := bSt! B8.res s8 ((pcB + W 108))
  have u8p : u8.pc = pcB + W 112 := rel_pc pcB 27 1
  have u8m : ∀ q, u8.getMem q = s8.getMem q := sMem rfl s8 _
  have u8r : RP [.x15] s8 u8 := sReg rfl s8 _
  have hj8 := jFt! hcB 28 u8 u8p (0x560000ef#32, 1376#21)
  let v8 := jSt! u8 1376#21
  obtain ⟨s9, hr9, s9p, s9r, hs9_10, hs9_11, hs9_12, hs9_13, hs9_14, _, s9o, s9m⟩ :=
    drRun hcRow (w := 54) (p := 0) (k := 9) (src := 0xfea4e0 + 8 * 945)
      (dst := 0xfea4e0 + 8 * 1180) (L := 235) (S := 439) (s := v8)
      d! d! d! d! d!
      (jPc! u8 u8p (1376#21, 0x2d44#64))
      ((u8r .x10 d!).trans hs8_10) ((u8r .x11 d!).trans hs8_11)
      ((u8r .x12 d!).trans hs8_12) ((u8r .x13 d!).trans hs8_13)
      ((u8r .x14 d!).trans hs8_14) rfl
      (fun i hi => (u8m _).trans (s8w 9 le_rfl i hi))
      d! d! d! d! (.inl d!)
  have s9p' : s9.pc = pcB + W 116 := rPc! u8 s9p u8p (pcB + W 116)
  have hs9_27 : s9.getReg .x27 = s.getReg .x27 := (s9r .x27 d!).trans ((u8r .x27 d!).trans hs8_27)
  have hr9a := sRun B9 rfl (cSub hcB 29 1 d!) s9 s9p' trivial
  let u9 := bSt! B9.res s9 ((pcB + W 116))
  have u9p : u9.pc = pcB + W 120 := rel_pc pcB 29 1
  have u9m : ∀ q, u9.getMem q = s9.getMem q := sMem rfl s9 _
  have u9r : RP [.x15] s9 u9 := sReg rfl s9 _
  have hj9 := jFt! hcB 30 u9 u9p (0x558000ef#32, 1368#21)
  let v9 := jSt! u9 1368#21
  obtain ⟨s10, hr10, s10p, s10r, _, hs10_11, _, _, _, _, s10o, s10m⟩ :=
    drRun hcRow (w := 54) (p := 0) (k := 10) (src := 0xfea4e0 + 8 * 1180)
      (dst := 0xfea4e0 + 8 * 1619) (L := 439) (S := 449) (s := v9)
      d! d! d! d! d!
      (jPc! u9 u9p (1368#21, 0x2d44#64))
      ((u9r .x10 d!).trans hs9_10) ((u9r .x11 d!).trans hs9_11)
      ((u9r .x12 d!).trans hs9_12) ((u9r .x13 d!).trans hs9_13)
      ((u9r .x14 d!).trans hs9_14) rfl
      (fun i hi => (u9m _).trans (s9o i hi))
      d! d! d! d! (.inl d!)
  have s10p' : s10.pc = pcB + W 124 := rPc! u9 s10p u9p (pcB + W 124)
  have hs10_27 : s10.getReg .x27 = s.getReg .x27 := (s10r .x27 d!).trans ((u9r .x27 d!).trans hs9_27)
  have hs10_m_s7 : MEO [(0xfea4e0, 0xfee580)] s7 s10 :=
    mTS (mTS (fun q hq => (u8m q).trans ((s8m q hq).trans (u7m q)))
      (fun q hq => (u9m q).trans (s9m q hq)) d! d!) s10m d! d!
  have hs10_m_s8 : MEO [(0xfec9c0, 0xfee580)] s8 s10 :=
    mTS (fun q hq => (u9m q).trans ((s9m q hq).trans (u8m q))) s10m d! d!
  have hs10_spec0 : DA ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 s10 :=
    pdS0
      (fun r hr => (s8w r hr).keep hs10_m_s8 (ic! r) (.inl (ic! r)))
      (s9o.keep (fun q hq => (s10m q hq).trans (u9m q)) d! (.inl d!)) s10o
  have hr10a := sRun B10 rfl (cSub hcB 31 3 d!) s10 s10p' trivial
  let u10 := bSt! B10.res s10 ((pcB + W 124))
  have u10p : u10.pc = pcB + W 136 := rel_pc pcB 31 3
  have u10m : ∀ q, u10.getMem q = s10.getMem q := sMem rfl s10 _
  have u10r : RP [.x10, .x12] s10 u10 := sReg rfl s10 _
  have hj10 := jFt! hcB 34 u10 u10p (0x3ec000ef#32, 1004#21)
  let v10 := jSt! u10 1004#21
  obtain ⟨s11, hr11, s11p, s11r, _, hs11_11, hs11_cp, s11m⟩ :=
    cwRun hcCopy (src := 0xff8e30) (dst := 0xfee580) (n := 961) (s := v10)
      (jPc! u10 u10p (1004#21, 0x2be8#64))
      rfl ((u10r .x11 d!).trans hs10_11) rfl d!
      d! d! d! d! (.inr d!)
  have s11p' : s11.pc = pcB + W 140 := rPc! u10 s11p u10p (pcB + W 140)
  have hs11_27 : s11.getReg .x27 = s.getReg .x27 := (s11r .x27 d!).trans ((u10r .x27 d!).trans hs10_27)
  have hs11_p8_rows : ∀ r ≤ 8, HR s11 54 8 r (0xfee580 + 8 * chainStart 54 r) (chainSpan 54 r) := by
    intro r hr i hi
    have hidx : chainStart 54 r + i < 961 := by
      have : chainStart 54 r + chainSpan 54 r ≤ 961 := by interval_cases r <;> decide
      omega
    have hread := hs11_cp (chainStart 54 r + i) hidx
    rw [show 0xfee580 + 8 * (chainStart 54 r + i) = 0xfee580 + 8 * chainStart 54 r + 8 * i by omega,
      show 0xff8e30 + 8 * (chainStart 54 r + i) = 0xff8e30 + 8 * chainStart 54 r + 8 * i by omega] at hread
    rw [hread, jal_getMem, u10m, read_away hs10_m_s7 o! (.inr o!), ← count_54_eq hr]
    exact hs7_dp54_r8 r hr i hi
  have hs11_spec1a : DA (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 s11 :=
    pdS1a hs11_p8_rows
  have hr11a := sRun B11 rfl (cSub hcB 35 5 d!) s11 s11p' trivial
  let u11 := bSt! B11.res s11 ((pcB + W 140))
  have u11p : u11.pc = pcB + W 160 := rel_pc pcB 35 5
  have u11m : ∀ q, u11.getMem q = s11.getMem q := sMem rfl s11 _
  have u11r : RP [.x10, .x12, .x13, .x14, .x15] s11 u11 := sReg rfl s11 _
  have hu11_10 : u11.getReg .x10 = W 0xfefce0 := by
    simp only [u11, SymState.toState_getReg, B11.res, RegFile.get, E.eval, BinOp.eval, hs11_11]; decide
  have hj11 := jFt! hcB 40 u11 u11p (0x530000ef#32, 1328#21)
  let v11 := jSt! u11 1328#21
  obtain ⟨s12, hr12, s12p, s12r, hs12_10, hs12_11, _, _, _, _, s12o, s12m⟩ :=
    drRun hcRow (w := 54) (p := 8) (k := 8) (src := 0xfefce0) (dst := 0xff0388) (L := 213) (S := 396) (s := v11)
      d! d! d! d! d!
      (jPc! u11 u11p (1328#21, 0x2d44#64))
      hu11_10 ((u11r .x11 d!).trans hs11_11) rfl rfl rfl rfl
      (fun i hi => (u11m _).trans (hs11_p8_rows 8 le_rfl i hi))
      d! d! d! d! (.inl d!)
  have s12p' : s12.pc = pcB + W 164 := rPc! u11 s12p u11p (pcB + W 164)
  have hs12_27 : s12.getReg .x27 = s.getReg .x27 := (s12r .x27 d!).trans ((u11r .x27 d!).trans hs11_27)
  have hr12a := sRun B12 rfl (cSub hcB 41 2 d!) s12 s12p' trivial
  let u12 := bSt! B12.res s12 ((pcB + W 164))
  have u12p : u12.pc = pcB + W 172 := rel_pc pcB 41 2
  have u12m : ∀ q, u12.getMem q = s12.getMem q := sMem rfl s12 _
  have u12r : RP [.x12, .x21] s12 u12 := sReg rfl s12 _
  have hu12_21 : u12.getReg .x21 = W 0xff0388 := by
    simp only [u12, SymState.toState_getReg, B12.res, RegFile.get, E.eval, hs12_10]
  have hj12 := jFt! hcB 43 u12 u12p (0x3c8000ef#32, 968#21)
  let v12 := jSt! u12 968#21
  obtain ⟨s13, hr13, s13p, s13r, _, hs13_11, hs13_cp, s13m⟩ :=
    cwRun hcCopy (src := 0xff0388) (dst := 0xff0fe8) (n := 239) (s := v12)
      (jPc! u12 u12p (968#21, 0x2be8#64))
      ((u12r .x10 d!).trans hs12_10) ((u12r .x11 d!).trans hs12_11) rfl d!
      d! d! d! d! (.inl d!)
  have s13p' : s13.pc = pcB + W 176 := rPc! u12 s13p u12p (pcB + W 176)
  have hs13_27 : s13.getReg .x27 = s.getReg .x27 := (s13r .x27 d!).trans ((u12r .x27 d!).trans hs12_27)
  have hs13_21 : s13.getReg .x21 = W 0xff0388 := (s13r .x21 d!).trans hu12_21
  have hs13_row9b : HR s13 54 8 9 0xff0fe8 239 := fun i hi =>
    (hs13_cp i hi).trans ((u12m _).trans (s12o i o!))
  have hr13a := sRun B13 rfl (cSub hcB 44 5 d!) s13 s13p' trivial
  let u13 := bSt! B13.res s13 ((pcB + W 176))
  have u13p : u13.pc = pcB + W 196 := rel_pc pcB 44 5
  have u13m : ∀ q, u13.getMem q = s13.getMem q := sMem rfl s13 _
  have u13r : RP [.x10, .x12, .x13, .x14, .x15] s13 u13 := sReg rfl s13 _
  have hu13_10 : u13.getReg .x10 = W 0xff0388 := by
    simp only [u13, SymState.toState_getReg, B13.res, RegFile.get, E.eval, hs13_21]
  have hj13 := jFt! hcB 49 u13 u13p (0x50c000ef#32, 1292#21)
  let v13 := jSt! u13 1292#21
  obtain ⟨t, hr14, ht_pc, ht_pres, _, _, _, _, _, _, s14o, s14m⟩ :=
    drRun hcRow (w := 54) (p := 8) (k := 9) (src := 0xff0388) (dst := 0xff1760) (L := 396) (S := 449) (s := v13)
      d! d! d! d! d!
      (jPc! u13 u13p (1292#21, 0x2d44#64))
      hu13_10 ((u13r .x11 d!).trans hs13_11) rfl rfl rfl rfl
      (fun i hi => (u13m _).trans ((read_away s13m o! (.inl o!)).trans ((u12m _).trans (s12o i hi))))
      d! d! d! d! (.inl d!)
  have ht_pc' : t.pc = 0x283c#64 := rPc! u13 ht_pc u13p (0x283c#64)
  have ht_27 : t.getReg .x27 = s.getReg .x27 := (ht_pres .x27 d!).trans ((u13r .x27 d!).trans hs13_27)
  have hm_pd : MEO [(0xfea4e0, 0xff2568)] s7 t := by
    have m1 : MEO [(0xfea4e0, 0xff0388)] s7 s11 :=
      mTS hs10_m_s7 (fun q hq => (s11m q hq).trans (u10m q)) d! d!
    have m2 : MEO [(0xff0388, 0xff1760)] s11 s13 :=
      mTS (fun q hq => (s12m q hq).trans (u11m q)) (fun q hq => (s13m q hq).trans (u12m q)) d! d!
    have m3 : MEO [(0xff1760, 0xff2568)] s13 t := fun q hq => (s14m q hq).trans (u13m q)
    exact mTS (mTS m1 m2 d! d!) m3 d! d!
  have hm_s10_t : MEO [(0xfee580, 0xff2568)] s10 t :=
    mTS (fun q hq => (s11m q hq).trans (u10m q))
      (mTS (mTS (fun q hq => (s12m q hq).trans (u11m q))
        (fun q hq => (s13m q hq).trans (u12m q)) d! d!)
        (fun q hq => (s14m q hq).trans (u13m q)) d! d!) d! d!
  have hm_s11_t : MEO [(0xff0388, 0xff2568)] s11 t :=
    mTS (mTS (fun q hq => (s12m q hq).trans (u11m q))
      (fun q hq => (s13m q hq).trans (u12m q)) d! d!)
      (fun q hq => (s14m q hq).trans (u13m q)) d! d!
  have hm_s12_t : MEO [(0xff0fe8, 0xff2568)] s12 t :=
    mTS (fun q hq => (s13m q hq).trans (u12m q)) (fun q hq => (s14m q hq).trans (u13m q)) d! d!
  have ht_tables : DA dT 0xff4a40 t :=
    kD hs7_tables (fun a lo _ => hm_pd a so!) (by rw [DpBoot.table_bytes]; decide)
  have ht_block : DA pdB 0xfea4e0 t := by
    rw [pd_spec_split]
    have hsp0 : DA ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk) 0xfea4e0 t :=
      kD hs10_spec0 (fun a _ hi => hm_s10_t a (by simp; rw [PairedDisk.chunk_len] at hi; simp [PairedDisk.size, PairedDisk.spec] at hi; omega))
        (by rw [PairedDisk.chunk_len]; decide)
    have hsp1a : DA (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk) 0xfee580 t :=
      kD hs11_spec1a (fun a _ hi => hm_s11_t a (by simp; rw [PairedDisk.chunk_len] at hi; simp [PairedDisk.size, PairedDisk.spec] at hi; omega))
        (by rw [PairedDisk.chunk_len]; decide)
    have h9a : DA (PairedDisk.chunk (8, 9, 396)) 0xff0388 t :=
      dataAt_pd_chunk (s12o.keep hm_s12_t d! (.inl d!)) (fun x hx h444 => by omega) (fun x hx => by simp [dpDegree]; omega)
    have h9b : DA (PairedDisk.chunk (8, 9, 239)) 0xff0fe8 t :=
      dataAt_pd_chunk (hs13_row9b.keep (fun q hq => (s14m q hq).trans (u13m q)) d! (.inl d!)) (fun x hx h444 => by omega) (fun x hx => by simp [dpDegree]; omega)
    have h10b : DA (PairedDisk.chunk (8, 10, 449)) 0xff1760 t :=
      dataAt_pd_chunk s14o (fun x hx h444 => by simp [dpDegree]; omega) (fun x hx => by simp [dpDegree]; omega)
    have l0 : ((PairedDisk.spec.take 12).flatMap PairedDisk.chunk).length = 16544 := by rw [PairedDisk.chunk_len]; decide
    have l1a : (((PairedDisk.spec.drop 12).take 9).flatMap PairedDisk.chunk).length = 7688 := by rw [PairedDisk.chunk_len]; decide
    have l9a : (PairedDisk.chunk (8, 9, 396)).length = 3168 := by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    have l9b : (PairedDisk.chunk (8, 9, 239)).length = 1912 := by rw [PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; rfl
    exact jD (jD (jD (jD hsp0 hsp1a (by rw [l0]) (by rw [l0]))
      h9a (by rw [lLA, l0, l1a]) (by rw [lLA, l0, l1a]))
      h9b (by rw [lLA, lLA, l0, l1a, l9a]) (by rw [lLA, lLA, l0, l1a, l9a]))
      h10b (by rw [lLA, lLA, lLA, l0, l1a, l9a, l9b])
      (by rw [lLA, lLA, lLA, l0, l1a, l9a, l9b])
  have hchain := hr0 |>.trans hj0 |>.trans hr1 |>.trans hr1a |>.trans hj1 |>.trans hr2
    |>.trans hr2a |>.trans hj2 |>.trans hr3 |>.trans hr3a |>.trans hj3 |>.trans hr4
    |>.trans hr4a |>.trans hj4 |>.trans hr5 |>.trans hr5a |>.trans hj5 |>.trans hr6
    |>.trans hr6a |>.trans hj6 |>.trans hr7 |>.trans hr7a |>.trans hj7 |>.trans hr8
    |>.trans hr8a |>.trans hj8 |>.trans hr9 |>.trans hr9a |>.trans hj9 |>.trans hr10
    |>.trans hr10a |>.trans hj10 |>.trans hr11 |>.trans hr11a |>.trans hj11 |>.trans hr12
    |>.trans hr12a |>.trans hj12 |>.trans hr13 |>.trans hr13a |>.trans hj13 |>.trans hr14
  exact ⟨t, _, by decide, hchain, ht_pc', ht_27, ht_tables, ht_block, mem_trans_two hs7_m_s hm_pd⟩
end DpSym
def p1_wr : Rng := [(0xfd8000,0xfd83a0),(0xfea4c0,0xfea4e0),(0xff2588,0xff2598),(0xffcf70,0xffcf80)]
theorem ok_p1 : rCk p1_wr 650 0x26f0#64 [(.x2,0xfffc60#64)] (ldD ((RAW_BOOT_ADDR - MB) / 8) (.leaf none) rBL) 0x2738#64 [(.x27,0xfd8000#64)] (fun m => ckD m ((0xfd8000 - MB) / 8) rBL && ckD m ((0xfea4c0 - MB) / 8) pdM && ckD m ((0xff2588 - MB) / 8) pdK && ckD m ((0xffcf70 - MB) / 8) (DpBoot.fixedTail.take 16)) = true := dk!
theorem run_p1 {g : MS} (hpc : g.pc = 0x26f0#64) (hx2 : g.getReg .x2 = W RAW_BOOT_ADDR)
    (hraw : DA rBD RAW_BOOT_ADDR g) :
    ∃ g' c, SS sGI g 650 c g' ∧ g'.pc = 0x2738#64 ∧ g'.getReg .x27 = 0xfd8000#64 ∧
      DA rBD 0xfd8000 g' ∧ DA pdM 0xfea4c0 g' ∧ DA pdK 0xff2588 g' ∧
      (∀ i < 2, g'.getMem (W (0xffcf70 + 8 * i)) = b2W ((DpBoot.fixedTail.drop (8 * i)).take 8)) ∧
      MEO p1_wr g g' := by
  have hx2' : g.getReg .x2 = 0xfffc60#64 := hx2.trans d!
  have hrl : rBL.length = 928 := by rw [← rBE, rawBootData_len]
  obtain ⟨g', c, cs, hst, hcm, hpc', hrh, hmem, hfr⟩ := rCkS ok_p1 hpc (by simp [rH, hx2'])
    (ldD_m d! d! (by rw [hrl]) (by rw [hrl]; decide) (fun _ _ _ hw => by cases hw) (rBE ▸ hraw)) d!
  simp only [rH] at hrh; simp only [bA] at hmem; obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hmem
  refine ⟨g', c, hst, hpc', hrh.1,
    rBE.symm ▸ da_ckD hcm d! d! (by rw [hrl]; decide) h1,
    da_ckD hcm d! d! d! h2, da_ckD hcm d! d! d! h3, fun i hi => ?_, hfr⟩
  simpa using sl_ckD hcm (base := 0xffcf70) (wOff := 0) (wLen := 2) (bs := fT)
    d! d! (by rw [DpBoot.tail_len]; decide) d! (by simpa using h4) i hi
def r2_0 : RW := [(.x1,0x2758#64),(.x2,0xfd806a#64),(.x5,0x0#64),(.x6,0x3c735c0#64),(.x7,0x23#64),(.x10,0xff4210#64),(.x13,0x7#64),(.x14,0x1#64),(.x27,0xfd8000#64),(.x28,0x3#64),(.x30,0x8000#64),(.x31,0x48#64)]
theorem ok_p2_0 : cZ 0xff3c90 0 176 4900 0x2738#64 0x2e34#64 [(.x27,0xfd8000#64)] r2_0 dF = true := dk!
def r2_1 : RW := [(.x1,0x2764#64),(.x2,0xfd8076#64),(.x5,0x0#64),(.x6,0xff35c0#64),(.x7,0x8#64),(.x10,0xff4790#64),(.x12,0x35#64),(.x13,0x6#64),(.x14,0x4#64),(.x27,0xfd8000#64),(.x28,0x6#64),(.x30,0x8000#64),(.x31,0x48#64)]
theorem ok_p2_1 : cZ 0xff3c90 176 176 4900 0x2e34#64 0x2e40#64 r2_0 r2_1 dF = true := dk!
theorem ok_p2_2 : cZ 0xff3c90 352 86 2369 0x2e40#64 0x2764#64 r2_1 [(.x27,0xfd8000#64)] dF = true := dk!
theorem run_p2 {g0 : MS} (hpc : g0.pc = 0x2738#64) (hx27 : g0.getReg .x27 = 0xfd8000#64)
    (hraw : DA rBD 0xfd8000 g0) (hz : ∀ a : Word, 0xff3c90 ≤ a.toNat → a.toNat < 0xff4a40 → g0.getMem a = 0#64) :
    ∃ g3 c, SS sGI g0 12169 c g3 ∧ g3.pc = 0x2764#64 ∧ g3.getReg .x27 = 0xfd8000#64 ∧
      DA dF 0xff3c90 g3 ∧ MEO [(0xff3c90, 0xff4a40)] g0 g3 := by
  have hf0 : MEO [(0xff3c90, 0xff3c90 + 8 * 0)] g0 g0 := fun _ _ => rfl
  obtain ⟨g1,c1,hst1,hp1,hr1,hs1,hb1,hf1⟩ := sZS (zLo:=0xff3c90) (zHi:=0xff4a40) ok_p2_0 d! d! (by rw [DpBoot.folds_len]; try decide) d! d! d! hf0 hraw d! hz hpc (by simp [rH, hx27]) d!
  obtain ⟨g2,c2,hst2,hp2,hr2,hs2,hb2,hf2⟩ := sZS (zLo:=0xff3c90) (zHi:=0xff4a40) ok_p2_1 d! d! (by rw [DpBoot.folds_len]; try decide) d! d! d! hf1 hraw d! hz hp1 hr1 d!
  obtain ⟨g3,c3,hst3,hp3,hr3,hs3,hb3,hf3⟩ := sZS (zLo:=0xff3c90) (zHi:=0xff4a40) ok_p2_2 d! d! (by rw [DpBoot.folds_len]; try decide) d! d! d! hf2 hraw d! hz hp2 hr2 d!
  have ht1 := mAdj d! d! hb2 hb3
  simp only [rH] at hr3
  refine ⟨g3, c1 + c2 + c3, ssE ((hst1.trans hst2).trans hst3) d! rfl, hp3, hr3.1, ?_, hf3⟩
  intro i hi; rw [DpBoot.folds_len] at hi
  if hc0 : i < 176 then rw [mPt ht1 o! so!]; simpa using hs1 i hc0
  else if hc1 : i < 352 then rw [mPt hb3 o! so!]; have h := hs2 (i - 176) o!; rw [show 176 + (i - 176) = i by omega] at h; exact h
  else have h := hs3 (i - 352) o!; rw [show 352 + (i - 352) = i by omega] at h; exact h
theorem ok_p3_0 : cZ 0xfe9cc0 0 256 3974 0x2764#64 0x2774#64 [(.x27,0xfd8000#64)] [(.x27,0xfd8000#64)] pdD = true := dk!
theorem run_p3 {g0 : MS} (hpc : g0.pc = 0x2764#64) (hx27 : g0.getReg .x27 = 0xfd8000#64)
    (hraw : DA rBD 0xfd8000 g0) (hz : ∀ a : Word, 0xfe9cc0 ≤ a.toNat → a.toNat < 0xfea4c0 → g0.getMem a = 0#64) :
    ∃ g1 c, SS sGI g0 3974 c g1 ∧ g1.pc = 0x2774#64 ∧ g1.getReg .x27 = 0xfd8000#64 ∧
      DA pdD 0xfe9cc0 g1 ∧ MEO [(0xfe9cc0, 0xfea4c0)] g0 g1 := by
  have hf0 : MEO [(0xfe9cc0, 0xfe9cc0 + 8 * 0)] g0 g0 := fun _ _ => rfl
  obtain ⟨g1,c1,hst1,hp1,hr1,hs1,_,hf1⟩ := sZS (zLo:=0xfe9cc0) (zHi:=0xfea4c0) ok_p3_0 d! d! (by rw [PairedDisk.dataBytes_length]; try decide) d! d! d! hf0 hraw d! hz hpc (by simp [rH, hx27]) d!
  simp only [rH] at hr1
  exact ⟨g1, c1, hst1, hp1, hr1.1, fun i hi => by rw [PairedDisk.dataBytes_length] at hi; simpa using hs1 i o!, hf1⟩
def p5_wr : Rng := [(0xfd4000,0xfd4120),(0xfd4140,0xfd4260),(0xfd4280,0xfd43a0),(0xfd43c0,0xfd44e0)]
theorem ok_p5 : rCk p5_wr 2979 0x283c#64 [(.x27,0xfd8000#64)] rbM 0x2844#64 [(.x27,0xfd8000#64)] ckRt = true := dk!
theorem run_p5 {g : MS} (hpc : g.pc = 0x283c#64) (hx27 : g.getReg .x27 = 0xfd8000#64) (hraw : DA rBD 0xfd8000 g) :
    ∃ g' c, SS sGI g 2979 c g' ∧ g'.pc = 0x2844#64 ∧ g'.getReg .x27 = 0xfd8000#64 ∧
      (∀ (f : Fin 4) (j : Nat), j < 36 → g'.getMem (W (0xfd4000 + 320 * f.val + 8 * j)) = routeSlotWord f j) ∧
      MEO p5_wr g g' := by
  obtain ⟨g', c, cs, hst, hcm, hpc', hrh, hck, hfr⟩ := rCkS ok_p5 hpc (by simp [rH, hx27]) (rbM_m hraw) d!
  simp only [rH] at hrh; exact ⟨g', c, hst, hpc', hrh.1, rt_ckRt hcm hck, hfr⟩
def r6_0 : RW := [(.x1,0x2854#64),(.x4,0xfd8105#64),(.x10,0xfd807c#64),(.x11,0xff2fd0#64),(.x12,0x2#64),(.x13,0xfd8112#64),(.x14,0x16#64),(.x15,0xfd80c2#64),(.x16,0xff2fb0#64),(.x17,0x0#64),(.x18,0x700000#64),(.x19,0xad9bc0#64),(.x20,0x1#64),(.x21,0x4#64),(.x22,0x80#64),(.x23,0x200#64),(.x24,0x9#64),(.x26,0x0#64),(.x27,0x2#64),(.x28,0x13e2da#64),(.x29,0x50#64)]
theorem ok_p6_0 : rCk [(0xff2970,0xff2fb8)] 2027 0x2844#64 [(.x27,0xfd8000#64)] rbM 0x2fb4#64 r6_0 (fun m => ckN m ((0xff2970 + 8 * 0 - MB) / 8) 201 (BootPack.signPreNat >>> (64 * 0))) = true := dk!
theorem ok_p6_1 : rCk [(0xff2fb8,0xff3c90)] 3256 0x2fb4#64 r6_0 rbM 0x2854#64 [] (fun m => ckN m ((0xff2970 + 8 * 201 - MB) / 8) 411 (BootPack.signPreNat >>> (64 * 201))) = true := dk!
theorem run_p6 {g0 : MS} (hpc : g0.pc = 0x2844#64) (hx27 : g0.getReg .x27 = 0xfd8000#64) (hraw : DA rBD 0xfd8000 g0) :
    ∃ g2 c, SS sGI g0 5283 c g2 ∧ g2.pc = 0x2854#64 ∧
      (∀ i < 612, g2.getMem (W (0xff2970 + 8 * i)) = W (BootPack.signPreNat >>> (64 * i))) ∧
      MEO [(0xff2970, 0xff3c90)] g0 g2 := by
  obtain ⟨g1, c1, cs1, hst1, hcm1, hp1, hr1, hc1, hb1⟩ := rCkS ok_p6_0 hpc (by simp [rH, hx27]) (rbM_m hraw) d!
  obtain ⟨g2, c2, cs2, hst2, hcm2, hp2, _, hc2, hb2⟩ := rCkS ok_p6_1 hp1 hr1 (rbM_m (kdO hraw hb1 (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp))) d!
  have hs1 := nw_ckN hcm1 (base:=0xff2970) (wOff:=0) (count:=201) (M:=BootPack.signPreNat) d! d! d! hc1
  have hs2 := nw_ckN hcm2 (base:=0xff2970) (wOff:=201) (count:=411) (M:=BootPack.signPreNat) d! d! d! hc2
  refine ⟨g2, c1 + c2, ssE (hst1.trans hst2) d! rfl, hp2, ?_, mAdj d! d! hb1 hb2⟩
  intro i hi
  if h1 : i < 201 then rw [mPt hb2 o! so!]; simpa using hs1 i h1
  else have h := hs2 (i - 201) o!; rw [show 201 + (i - 201) = i by omega] at h; exact h
def r7_0 : RW := [(.x6,0x1#64),(.x8,0xfd8048#64),(.x9,0xffd4b8#64),(.x10,0xfd82c2#64),(.x11,0xa0#64),(.x12,0x2#64),(.x13,0x5#64),(.x14,0x9#64),(.x15,0xc#64),(.x16,0x11#64),(.x17,0x0#64),(.x18,0x11#64),(.x19,0x2#64),(.x20,0x2#64),(.x21,0xf#64),(.x22,0x5#64),(.x24,0xa#64),(.x25,0xa#64),(.x26,0xfd8000#64),(.x27,0xfd82be#64),(.x29,0xa0502#64)]
theorem ok_p7_0 : cZ 0xffcf70 2 167 5087 0x2854#64 0x2964#64 [] r7_0 fT = true := dk!
def r7_1 : RW := [(.x8,0xfd804c#64),(.x9,0xffd840#64),(.x10,0xfd82c2#64),(.x11,0x14f#64),(.x12,0x5#64),(.x13,0x4#64),(.x14,0x7#64),(.x15,0x7#64),(.x16,0x6#64),(.x17,0x3#64),(.x18,0x9#64),(.x19,0x1#64),(.x20,0x0#64),(.x21,0x9#64),(.x22,0x5#64),(.x24,0x1#64),(.x25,0x4#64),(.x26,0xfd8000#64),(.x27,0xfd82bf#64),(.x29,0x3010500#64)]
theorem ok_p7_1 : cZ 0xffcf70 169 113 5100 0x2964#64 0x291c#64 r7_0 r7_1 fT = true := dk!
def r7_2 : RW := [(.x8,0xfd804c#64),(.x9,0xffde10#64),(.x10,0xfd82c2#64),(.x11,0x225#64),(.x12,0x3#64),(.x13,0x4#64),(.x14,0x7#64),(.x15,0x7#64),(.x16,0x6#64),(.x17,0x3#64),(.x18,0x9#64),(.x19,0x1#64),(.x20,0x5#64),(.x21,0x4#64),(.x22,0x0#64),(.x24,0x1#64),(.x25,0x4#64),(.x26,0xfd8000#64),(.x27,0xfd82bf#64),(.x29,0x3010005#64)]
theorem ok_p7_2 : cZ 0xffcf70 282 186 5056 0x291c#64 0x2908#64 r7_1 r7_2 fT = true := dk!
def r7_3 : RW := [(.x3,0x2910#64),(.x5,0xfd8315#64),(.x8,0xfd8050#64),(.x9,0xffe098#64),(.x10,0xfd82c2#64),(.x11,0x29a#64),(.x12,0x3#64),(.x13,0x3#64),(.x14,0x5#64),(.x15,0x6#64),(.x16,0x7#64),(.x17,0x5#64),(.x18,0x9#64),(.x19,0x1#64),(.x20,0x0#64),(.x21,0x9#64),(.x22,0x3#64),(.x24,0x5#64),(.x25,0x6#64),(.x26,0xfd8000#64),(.x27,0xfd82c0#64),(.x29,0x1050300#64)]
theorem ok_p7_3 : rCk [(0xffde10,0xffe098)] 2550 0x2908#64 r7_2 (ldD ((0xffdf00 - MB) / 8) (ldZ ((0xffde10 - MB) / 8) 30 rbM) ((vmSignData.drop 0).take (8 * 51))) 0x2b70#64 r7_3 (fun m => ckD m ((0xffcf70 + 8 * 468 - MB) / 8) ((DpBoot.fixedTail.drop (8 * 468)).take (8 * 81))) = true := dk!
def r7_4 : RW := [(.x6,0x1#64),(.x8,0xfd8050#64),(.x9,0xffe600#64),(.x10,0xfd82c2#64),(.x11,0x383#64),(.x12,0x3#64),(.x13,0x3#64),(.x14,0x5#64),(.x15,0x6#64),(.x16,0x7#64),(.x17,0x5#64),(.x18,0x9#64),(.x19,0x1#64),(.x20,0x3#64),(.x22,0x6#64),(.x24,0x0#64),(.x25,0x0#64),(.x26,0xfd8000#64),(.x27,0xfd82c0#64),(.x29,0x603#64)]
theorem ok_p7_4 : cD 549 173 5077 0x2b70#64 0x2964#64 r7_3 r7_4 = true := dk!
def r7_5 : RW := [(.x6,0x1#64),(.x8,0xfd8054#64),(.x9,0xffeb50#64),(.x10,0xfd82c2#64),(.x11,0x46b#64),(.x12,0x3#64),(.x13,0x2#64),(.x14,0x6#64),(.x15,0x6#64),(.x16,0x7#64),(.x17,0x5#64),(.x18,0x9#64),(.x19,0x1#64),(.x20,0x2#64),(.x21,0x7#64),(.x22,0x0#64),(.x24,0x2#64),(.x25,0x7#64),(.x26,0xfd8000#64),(.x27,0xfd82c1#64),(.x29,0x5020002#64)]
theorem ok_p7_5 : cD 722 170 5089 0x2964#64 0x2964#64 r7_4 r7_5 = true := dk!
def r7_6 : RW := [(.x6,0x1#64),(.x9,0xfff070#64),(.x10,0xfd82c2#64),(.x11,0x54b#64),(.x12,0x3#64),(.x13,0x1#64),(.x14,0x4#64),(.x15,0x6#64),(.x16,0x8#64),(.x17,0x8#64),(.x18,0x8#64),(.x19,0x0#64),(.x20,0x0#64),(.x21,0x8#64),(.x22,0x0#64),(.x24,0x5#64),(.x25,0x8#64),(.x26,0xfd8000#64),(.x29,0x3050000#64)]
theorem ok_p7_6 : cD 892 164 5060 0x2964#64 0x2964#64 r7_5 r7_6 = true := dk!
def r7_7 : RW := [(.x6,0x2#64),(.x9,0xfff5c0#64),(.x10,0xfd82c2#64),(.x11,0x649#64),(.x12,0x2#64),(.x13,0x1#64),(.x14,0x4#64),(.x15,0x6#64),(.x16,0x8#64),(.x17,0x8#64),(.x18,0x8#64),(.x19,0x0#64),(.x20,0x2#64),(.x21,0x6#64),(.x22,0x1#64),(.x24,0x4#64),(.x25,0x5#64),(.x26,0xfd8000#64),(.x29,0x1040102#64)]
theorem ok_p7_7 : cD 1056 170 5052 0x2964#64 0x2960#64 r7_6 r7_7 = true := dk!
theorem ok_p7_8 : cD 1226 62 2629 0x2960#64 0x29b0#64 r7_7 [(.x9,0xfff7b0#64),(.x26,0xfd8000#64)] = true := dk!
theorem run_p7 {g0 : MS} (hpc : g0.pc = 0x2854#64) (hraw : DA rBD 0xfd8000 g0)
    (hz : ∀ a : Word, 0xffcf80 ≤ a.toNat → a.toNat < VM_DATA_BASE → g0.getMem a = 0#64) (hdisk : DA vmSignData VM_DATA_BASE g0) :
    ∃ g9 c, SS sGI g0 40700 c g9 ∧
      g9.pc = 0x29b0#64 ∧ g9.getReg .x9 = 0xfff7b0#64 ∧ g9.getReg .x26 = 0xfd8000#64 ∧
      (∀ i < 1286, g9.getMem (W (0xffcf80 + 8 * i)) = b2W ((DpBoot.fixedTail.drop (16 + 8 * i)).take 8)) ∧
      MEO [(0xffcf80, 0xfff7b0)] g0 g9 := by
  have hf0 : MEO [(0xffcf80, 0xffcf70 + 8 * 2)] g0 g0 := fun _ _ => rfl
  obtain ⟨g1,c1,hst1,hp1,hr1,hs1,hb1,hf1⟩ := sZS (zLo:=0xffcf80) (zHi:=VM_DATA_BASE) ok_p7_0 d! d! (by rw [DpBoot.tail_len]; decide) d! d! d! hf0 hraw d! hz hpc trivial d!
  obtain ⟨g2,c2,hst2,hp2,hr2,hs2,hb2,hf2⟩ := sZS (zLo:=0xffcf80) (zHi:=VM_DATA_BASE) ok_p7_1 d! d! (by rw [DpBoot.tail_len]; decide) d! d! d! hf1 hraw d! hz hp1 hr1 d!
  obtain ⟨g3,c3,hst3,hp3,hr3,hs3,hb3,hf3⟩ := sZS (zLo:=0xffcf80) (zHi:=VM_DATA_BASE) ok_p7_2 d! d! (by rw [DpBoot.tail_len]; decide) d! d! d! hf2 hraw d! hz hp2 hr2 d!
  have hraw3 := kdO hraw hf3 (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp)
  have hdk3 : DA ((vmSignData.drop 0).take (8 * 51)) 0xffdf00 g3 := by simpa [VM_DATA_BASE] using kdO (da_sl hdisk (wOff := 0) (wLen := 51) (by rw [vmSignData_len]; decide)) hf3 (by simp [vmSignData_len, VM_DATA_BASE, MEMORY_BYTES]) (by simp [vmSignData_len, VM_DATA_BASE])
  obtain ⟨g4, c4, cs4, hst4, hcm4, hp4, hr4, hc4, hb4⟩ := rCkS ok_p7_3 hp3 hr3 (ldD_m (base := 0xffdf00) d! d! (by simp [vmSignData_len]) (by simp [vmSignData_len, MEMORY_BYTES]) (ldZ_m 30 _ rbM g3 d! (rbM_m hraw3) (fun i hi => (mPt hf3 (by unfold MB MEM_BASE; omega) (by simp; unfold MB MEM_BASE; omega)).trans (hz _ (by rw [bvN (by unfold MB MEM_BASE; omega)]; unfold MB MEM_BASE; omega) (by rw [bvN (by unfold MB MEM_BASE; omega)]; unfold MB MEM_BASE VM_DATA_BASE; omega)))) hdk3) d!
  have hs4 := sl_ckD hcm4 (base:=0xffcf70) (wOff:=468) (wLen:=81) (bs:=fT) d! d! (by rw [DpBoot.tail_len]; decide) d! hc4
  have hf4 : MEO [(0xffcf80, 0xffe098)] g0 g4 := mAdj d! d! hf3 hb4
  obtain ⟨g5,c5,hst5,hp5,hr5,hs5,hb5,hf5⟩ := sDS ok_p7_4 d! d! hf4 hraw hdisk hp4 hr4 d!
  obtain ⟨g6,c6,hst6,hp6,hr6,hs6,hb6,hf6⟩ := sDS ok_p7_5 d! d! hf5 hraw hdisk hp5 hr5 d!
  obtain ⟨g7,c7,hst7,hp7,hr7,hs7,hb7,hf7⟩ := sDS ok_p7_6 d! d! hf6 hraw hdisk hp6 hr6 d!
  obtain ⟨g8,c8,hst8,hp8,hr8,hs8,hb8,hf8⟩ := sDS ok_p7_7 d! d! hf7 hraw hdisk hp7 hr7 d!
  obtain ⟨g9,c9,hst9,hp9,hr9,hs9,hb9,hf9⟩ := sDS ok_p7_8 d! d! hf8 hraw hdisk hp8 hr8 d!
  have ht7 : MEO [(0xfff070, 0xfff7b0)] g7 g9 := mAdj d! d! hb8 hb9
  have ht6 : MEO [(0xffeb50, 0xfff7b0)] g6 g9 := mAdj d! d! hb7 ht7
  have ht5 : MEO [(0xffe600, 0xfff7b0)] g5 g9 := mAdj d! d! hb6 ht6
  have ht4 : MEO [(0xffe098, 0xfff7b0)] g4 g9 := mAdj d! d! hb5 ht5
  have ht3 : MEO [(0xffde10, 0xfff7b0)] g3 g9 := mAdj d! d! hb4 ht4
  have ht2 : MEO [(0xffd840, 0xfff7b0)] g2 g9 := mAdj d! d! hb3 ht3
  have ht1 : MEO [(0xffd4b8, 0xfff7b0)] g1 g9 := mAdj d! d! hb2 ht2
  simp only [rH] at hr9
  refine ⟨g9, c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9, ssE ((((((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hst8).trans hst9) d! rfl, hp9, hr9.1, hr9.2.1, ?_, hf9⟩
  intro i hi
  if hc0 : i < 167 then exact pickFt hs1 ht1 o! hc0 d! o! else
  if hc1 : i < 280 then exact pickFt hs2 ht2 o! hc1 d! o! else
  if hc2 : i < 466 then exact pickFt hs3 ht3 o! hc2 d! o! else
  if hc3 : i < 547 then exact pickFt hs4 ht4 o! hc3 d! o! else
  if hc4 : i < 720 then exact pickFt hs5 ht5 o! hc4 d! o! else
  if hc5 : i < 890 then exact pickFt hs6 ht6 o! hc5 d! o! else
  if hc6 : i < 1054 then exact pickFt hs7 ht7 o! hc6 d! o! else
  if hc7 : i < 1224 then exact pickFt hs8 hb9 o! hc7 d! o! else
    have h := hs9 (i - 1224) o!; rw [show 0xffcf70 + 8 * (1226 + (i - 1224)) = 0xffcf80 + 8 * i by omega, show 8 * (1226 + (i - 1224)) = 16 + 8 * i by omega] at h; exact h
def p8_wr : Rng := [(0xfe9cb8,0xfe9cc0),(0xff2568,0xff2588),(0xfff7b0,0x1000000)]
theorem ok_p8 : rCk p8_wr 3288 0x29b0#64 [(.x9,0xfff7b0#64),(.x26,0xfd8000#64)] rbM BOOT_EXIT_PC [(.x2,0xfe9cc0#64)] (fun m => (m.get 8 ((0xfe9cb8 - MB) / 8) == some 0#64) && ckD m ((0xff2568 - MB) / 8) pdL && ckD m ((0xffcf70 + 8 * 1288 - MB) / 8) ((DpBoot.fixedTail.drop (8 * 1288)).take (8 * 266))) = true := dk!
theorem run_p8 {g : MS} (hpc : g.pc = 0x29b0#64) (hx9 : g.getReg .x9 = 0xfff7b0#64)
    (hx26 : g.getReg .x26 = 0xfd8000#64) (hraw : DA rBD 0xfd8000 g) :
    ∃ gf c, SS sGI g 3288 c gf ∧ gf.pc = BOOT_EXIT_PC ∧ gf.getReg .x2 = W 0xfe9cc0 ∧
      gf.getMem (W 0xfe9cb8) = 0#64 ∧ DA pdL 0xff2568 gf ∧
      (∀ i < 266, gf.getMem (W (0xfff7b0 + 8 * i)) = b2W ((DpBoot.fixedTail.drop (10304 + 8 * i)).take 8)) ∧
      MEO p8_wr g gf := by
  obtain ⟨gf, c, cs, hst, hcm, hpc', hrh, hmem, hfr⟩ := rCkS ok_p8 hpc (by simp [rH, hx9, hx26]) (rbM_m hraw) d!
  simp only [rH] at hrh; simp only [bA, beq_iff_eq] at hmem; obtain ⟨⟨hpad_c, hlit_c⟩, hft_c⟩ := hmem
  have hpad : gf.getMem (W 0xfe9cb8) = 0#64 := by
    have h1 := hcm.memEq ((0xfe9cb8 - MB) / 8) d! 0#64 hpad_c
    rw [show MB + 8 * ((0xfe9cb8 - MB) / 8) = 0xfe9cb8 by decide] at h1; exact h1
  have hft := sl_ckD hcm (base := 0xffcf70) (wOff := 1288) (wLen := 266) (bs := fT)
    d! d! (by rw [DpBoot.tail_len]; try decide) d! hft_c
  refine ⟨gf, c, hst, hpc', hrh.1, hpad, da_ckD hcm d! d! d! hlit_c, fun i hi => ?_, hfr⟩
  have h := hft i hi; rw [show 0xffcf70 + 8 * (1288 + i) = 0xfff7b0 + 8 * i by omega, show 8 * (1288 + i) = 10304 + 8 * i by omega] at h; exact h

theorem guest_boot_jump0 : signGuestCode[0]'(by rw [signGuestCode_len]; decide) = 0x6f00106f#32 := dk!
theorem guest_boot_exit_call : CallNativeAt sGI BOOT_EXIT_PC 0x1b40#64 := by
  refine ⟨⟨d!, d!, d!, ?_⟩, d!, d!, d!⟩
  have hsub : (signGuestCode.drop 1753).take 1 = [callNativeWord 0x1b40#64] := dk!
  refine ⟨signGuestCode.drop 1754, ?_⟩
  change [callNativeWord 0x1b40#64] ++ signGuestCode.drop 1754 = signGuestCode.drop 1753
  rw [← hsub]; simpa [List.drop_drop] using List.take_append_drop 1 (signGuestCode.drop 1753)
theorem blobAt_of_dataAt {s : MS} (h : DA vmSignData VM_DATA_BASE s) : BlobAt s := fun k hk => by
  have hbd := SignVm.vmData_bounds; have hlen := SignVm.vmSignData_len
  have h1 := Lz.getByte_of_dataAt hbd.2.1 h k o! (by dsimp [VM_DATA_BASE]; omega)
  rw [h1, gEq hk]; rfl
theorem htab0_of_dataAt {s : MS} (h : DA vmSignData VM_DATA_BASE s) :
    s.getMem (W VM_DATA_BASE + 16#64) = SignVm.HTAB_QWORD := by
  have h2 := h 2 (by rw [vmSignData_len]; decide)
  rw [show (W VM_DATA_BASE : Word) + 16#64 = W (VM_DATA_BASE + 8 * 2) by decide, h2, SignVm.vmData_htab0]

theorem guest_boot_safe {s : MS} {pre : LB}
    (hpre_len : pre.length = 4896) (hpre_match : Lz.bytesMatch pre BootPack.signPreNat 0 = true)
    (_hreg0 : ∀ r : Reg, r ≠ .x2 → s.getReg r = 0#64) (hdisk : DA vmSignData VM_DATA_BASE s)
    (hzero : ∀ a : Word, MB ≤ a.toNat → a.toNat < VM_DATA_BASE → s.getMem a = 0#64) :
    ∃ gf k c, k ≤ 195000 ∧ SS sGI (bootGuestInit s) k c gf ∧
      gf.pc = BOOT_EXIT_PC ∧ gf.getReg .x2 = W 0xfe9cc0 ∧ gf.getMem (W 0xfe9cb8) = 0#64 ∧
      DA ((PairedDisk.pool ++ pre) ++ verifyData) 0xfe9cc0 gf ∧ RouteTabAt gf ∧
      MEO [(MB, MEMORY_BYTES)] s gf := by
  set g0 := bootGuestInit s
  have hfj0 : fetch sGI g0 = some (.base (.JAL .x0 0x0016f0#21)) := by
    unfold fetch; have hg0_pc : g0.pc = 0x1000#64 := rfl; have hcode : sGI.code = signGuestCode := rfl
    rw [hg0_pc, hcode, if_pos d!, show ((0x1000#64 : Word).toNat - 0x1000) / 4 = 0 by decide,
      gEq (by rw [signGuestCode_len]; decide), guest_boot_jump0]; rfl
  have hst0 : SS sGI g0 1 1 (g0.setPC (W BOOT_PC_BASE)) := by
    have hpc1 : g0.pc + signExtend21 0x0016f0#21 = W BOOT_PC_BASE := by
      change (0x1000#64 : Word) + signExtend21 0x0016f0#21 = W BOOT_PC_BASE; decide
    exact hpc1 ▸ SafeSteps.of_j hfj0
  set g1 := g0.setPC (W BOOT_PC_BASE)
  have hg1_mem : ∀ a, g1.getMem a = s.getMem a := fun _ => rfl
  have hg1_x2 : g1.getReg .x2 = W RAW_BOOT_ADDR := by
    unfold g1 g0 bootGuestInit; rw [mRP, mRP, MachineState.getReg_setReg_eq d!]
  have hg1_raw : DA rBD RAW_BOOT_ADDR g1 := fun i hi => by
    rw [hg1_mem]
    have h := hdisk (940 + i) (by rw [vmSignData_len]; rw [rawBootData_len] at hi; omega)
    rw [show VM_DATA_BASE + 8 * (940 + i) = RAW_BOOT_ADDR + 8 * i by unfold VM_DATA_BASE RAW_BOOT_ADDR; omega,
        show 8 * (940 + i) = 7520 + 8 * i by omega, ← List.drop_drop, rawBootData_eq] at h; exact h
  have hg1_disk : DA vmSignData VM_DATA_BASE g1 := fun i hi => (hg1_mem _).trans (hdisk i hi)
  have hg1_zero : ∀ a : Word, MB ≤ a.toNat → a.toNat < VM_DATA_BASE → g1.getMem a = 0#64 :=
    fun a h1 h2 => (hg1_mem a).trans (hzero a h1 h2)
  obtain ⟨g2, c1, hst1, hp2, hx27_2, hraw2, hmeta2, hcon2, hft0_2, hm12⟩ := run_p1 rfl hg1_x2 hg1_raw
  obtain ⟨g3, c2, hst2, hp3, hx27_3, hfolds3, hm23⟩ := run_p2 hp2 hx27_2 hraw2 (fun a h1 h2 =>
    (hm12 a (by simp [p1_wr]; omega)).trans (hg1_zero a (by unfold MB MEM_BASE; omega) (by unfold VM_DATA_BASE; omega)))
  have hm13 := mTr hm12 hm23
  have hraw3 := kdO hraw2 hm23 (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp)
  obtain ⟨g4, c3, hst3, hp4, hx27_4, hdb4, hm34⟩ := run_p3 hp3 hx27_3 hraw3 (fun a h1 h2 =>
    (hm13 a (by simp [p1_wr]; omega)).trans (hg1_zero a (by unfold MB MEM_BASE; omega) (by unfold VM_DATA_BASE; omega)))
  have hm14 := mTr hm13 hm34
  obtain ⟨g5, k4, hk4, hst4, hp5, hx27_5', htabs5, hblk5, hm45⟩ := DpSym.buildAllDp50_run_safe hp4
  have hx27_5 : g5.getReg .x27 = 0xfd8000#64 := hx27_5'.trans hx27_4
  have hm15 := mTr hm14 hm45
  have hraw5 := kdO hraw2 (mTr (mTr hm23 hm34) hm45) (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp)
  obtain ⟨g6, c5, hst5, hp6, hx27_6, hrt6, hm56⟩ := run_p5 hp5 hx27_5 hraw5
  have hm16 := mTr hm15 hm56
  have hraw6 := kdO hraw5 hm56 (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp [p5_wr])
  obtain ⟨g7, c6, hst6, hp7, hpre7, hm67⟩ := run_p6 hp6 hx27_6 hraw6
  have hm17 := mTr hm16 hm67
  have hraw7 := kdO hraw6 hm67 (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp)
  have hdisk7 : DA vmSignData VM_DATA_BASE g7 :=
    kdO hg1_disk hm17 (by rw [vmSignData_len]; decide) (by simp [p1_wr, p5_wr, vmSignData_len, VM_DATA_BASE])
  obtain ⟨g8, c7, hst7, hp8, hx9_8, hx26_8, hft1_8, hm78⟩ := run_p7 hp7 hraw7 (fun a h1 h2 =>
    (hm17 a (by simp [p1_wr, p5_wr]; unfold VM_DATA_BASE at h2; omega)).trans (hg1_zero a (by unfold MB MEM_BASE; omega) h2)) hdisk7
  have hraw8 := kdO hraw7 hm78 (by rw [rawBootData_len]; decide) (by rw [rawBootData_len]; simp)
  obtain ⟨gf, c8, hst8, hpf, hx2_f, hpad_f, hlit_f, hft2_f, hm8f⟩ := run_p8 hp8 hx9_8 hx26_8 hraw8
  have hm7f := mTr hm78 hm8f; have hm6f := mTr hm67 hm7f
  have hm5f := mTr hm56 hm6f; have hm4f := mTr hm45 hm5f
  have hm3f := mTr hm34 hm4f; have hm2f := mTr hm23 hm3f; have hm1f := mTr hm12 hm2f
  have hdB : DA pdD 0xfe9cc0 gf :=
    kdO hdb4 hm4f (by rw [PairedDisk.dataBytes_length]; decide) (by simp [p5_wr, p8_wr, PairedDisk.dataBytes_length])
  have hmt : DA pdM 0xfea4c0 gf :=
    kdO hmeta2 hm2f d! (by rw [show PairedDisk.metadata.length = 32 by decide]; simp [p5_wr, p8_wr])
  have hblk : DA pdB 0xfea4e0 gf :=
    kdO hblk5 hm5f (by rw [PairedDisk.block_len]; decide) (by simp [p5_wr, p8_wr, PairedDisk.block_len])
  have hcon : DA pdK 0xff2588 gf :=
    kdO hcon2 hm2f d! (by rw [show PairedDisk.constants.length = 16 by decide]; simp [p5_wr, p8_wr])
  have hz984 : DA (List.replicate 984 0#8) 0xff2598 gf := fun i hi => by
    rw [List.length_replicate] at hi
    rw [mPt hm1f o! (by simp [p1_wr, p5_wr, p8_wr]; omega),
        hg1_zero _ (by rw [bvN o!]; unfold MB MEM_BASE; omega)
                   (by rw [bvN o!]; unfold VM_DATA_BASE; omega)]
    have h8 : ((List.replicate 984 (0#8 : Byte)).drop (8 * i)).take 8 = List.replicate 8 0#8 := by
      rw [List.drop_replicate, List.take_replicate, show min 8 (984 - 8 * i) = 8 by omega]
    rw [h8]; decide
  have hpre : DA pre 0xff2970 gf := da_nw (count := 612) d! d! hpre_len hpre_match fun i hi => by
    rw [mPt hm7f o! (by simp [p8_wr]; omega)]; exact hpre7 i hi
  have hfolds : DA dF 0xff3c90 gf :=
    kdO hfolds3 hm3f (by rw [DpBoot.folds_len]; decide) (by simp [p5_wr, p8_wr, DpBoot.folds_len])
  have htabs : DA dT 0xff4a40 gf :=
    kdO htabs5 hm5f (by rw [DpBoot.table_bytes]; decide) (by simp [p5_wr, p8_wr, DpBoot.table_bytes])
  have hft : DA fT 0xffcf70 gf := fun i hi => by
    rw [DpBoot.tail_len] at hi
    by_cases h1 : i < 2
    · rw [mPt hm2f o! (by simp [p5_wr, p8_wr]; omega)]; exact hft0_2 i h1
    · by_cases h2 : i < 1288
      · rw [mPt hm8f o! (by simp [p8_wr]; omega)]
        have h := hft1_8 (i - 2) o!
        rw [show 0xffcf80 + 8 * (i - 2) = 0xffcf70 + 8 * i by omega, show 16 + 8 * (i - 2) = 8 * i by omega] at h; exact h
      · have h := hft2_f (i - 1288) o!
        rw [show 0xfff7b0 + 8 * (i - 1288) = 0xffcf70 + 8 * i by omega, show 10304 + 8 * (i - 1288) = 8 * i by omega] at h; exact h
  have hrt : RouteTabAt gf := fun f => by
    have hf := f.isLt
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [mPt hm6f o! (by simp [p8_wr]; omega)]; exact hrt6 f j hj
    · rw [mPt hm1f o! (by simp [p1_wr, p5_wr, p8_wr]; omega)]
      exact hg1_zero _ (by rw [bvN o!]; unfold MB MEM_BASE; omega)
                       (by rw [bvN o!]; unfold VM_DATA_BASE; omega)
  have hpool : DA PairedDisk.pool 0xfe9cc0 gf := by
    have htb : DA PairedDisk.tables 0xfea4c0 gf := jD hmt hblk d! d!
    have hcz : DA (pdK ++ List.replicate 984 0#8) 0xff2588 gf := jD hcon hz984 d! d!
    have hlcz : DA (pdL ++ (pdK ++ List.replicate 984 0#8)) 0xff2568 gf := jD hlit_f hcz d! d!
    have hdt : DA (pdD ++ PairedDisk.tables) 0xfe9cc0 gf :=
      jD hdB htb (by rw [PairedDisk.dataBytes_length]) (by rw [PairedDisk.dataBytes_length])
    have hpool_eq : PairedDisk.pool = (pdD ++ PairedDisk.tables) ++
        (pdL ++ (pdK ++ List.replicate 984 0#8)) := by simp only [PairedDisk.pool, List.append_assoc]
    rw [hpool_eq]
    have hlen_dt : (pdD ++ PairedDisk.tables).length = 34984 := by
      rw [lLA, PairedDisk.dataBytes_length, PairedDisk.tables, lLA, PairedDisk.block_len]; decide
    exact jD hdt hlcz (by rw [hlen_dt]) (by rw [hlen_dt])
  have hro : DA verifyData 0xff3c90 gf := by
    rw [DpBoot.original]
    exact jD (jD hfolds htabs (by rw [DpBoot.folds_len]) (by rw [DpBoot.folds_len]))
      hft (by rw [lLA, DpBoot.folds_len, DpBoot.table_bytes]) (by rw [lLA, DpBoot.folds_len, DpBoot.table_bytes])
  have hsuf : DA ((PairedDisk.pool ++ pre) ++ verifyData) 0xfe9cc0 gf :=
    jD (jD hpool hpre (by rw [PairedDisk.pool_len]) (by rw [PairedDisk.pool_len]))
      hro (by rw [lLA, PairedDisk.pool_len, hpre_len]) (by rw [lLA, PairedDisk.pool_len, hpre_len])
  have hmem_out : MEO [(MB, MEMORY_BYTES)] s gf := fun q hq => by
    have hq' := hq (MB, MEMORY_BYTES) s!
    exact (hm1f q (by simp [p1_wr, p5_wr, p8_wr]; unfold MB MEM_BASE MEMORY_BYTES at hq'; omega)).trans (hg1_mem q)
  have hsteps := (((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hst8
  exact ⟨gf, _, _, o!, hsteps, hpf, hx2_f, hpad_f, hsuf, hrt, hmem_out⟩

theorem signBoot_vm {im : Image}
    (hcE : CodeAt im 0x1000#64 [signBootEntry]) (hcVm : CodeAt im VM_CODE_BASE vmSignCode)
    {pre : LB} (hpre_len : pre.length = 4896) (hpre_match : Lz.bytesMatch pre BootPack.signPreNat 0 = true)
    {s : MS} (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = W VM_DATA_BASE)
    (hreg0 : ∀ r : Reg, r ≠ .x2 → s.getReg r = 0#64) (hdisk : DA vmSignData VM_DATA_BASE s)
    (hzero : ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < VM_DATA_BASE → s.getMem a = 0#64) :
    ∃ t m y, m ≤ 16000000 ∧ y ≤ 16000000 ∧ Steps im s m y t ∧
      t.pc = 0x1b40#64 ∧ t.getReg .x2 = W 0xfe9cc0 ∧ t.getMem (W 0xfe9cb8) = 0#64 ∧
      DA ((PairedDisk.pool ++ pre) ++ verifyData) 0xfe9cc0 t ∧ VmAndRoute t ∧
      MEO [(VM_LO, MEMORY_BYTES)] s t := by
  obtain ⟨h1, k1, hk1, st1, hm1⟩ :=
    boot_unpack hcE hcVm hpc hsp hreg0 (blobAt_of_dataAt hdisk) (htab0_of_dataAt hdisk)
      (fun a hlo hhi => hzero a hlo (by dsimp [VM_HI, VM_DATA_BASE] at hhi ⊢; omega))
  obtain ⟨gf, kg, cg, hkg, hgst, hgf_pc, hgf_sp, hgf_pad, hgf_suf, hgf_rt, hgf_out⟩ :=
    guest_boot_safe hpre_len hpre_match hreg0 hdisk
      (fun a hlo hhi => hzero a (by unfold VM_LO MB MEM_BASE at *; omega) hhi)
  obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2⟩ := emu_steps hcVm hgst hm1
  have hcall : CallNativeAt sGI gf.pc 0x1b40#64 := hgf_pc ▸ guest_boot_exit_call
  obtain ⟨t, k3, hk3, st3, ht_pc, _, ht_regs, _, _, ht_vm, ht_mem⟩ := emu_exit_native hcVm hm2 hcall
  have ht_rt : RouteTabAt t := fun f =>
    ⟨fun j hj => (ht_mem _ (Or.inr (by have := f.isLt; rw [bvN o!]; unfold VM_HI; omega))).trans ((hgf_rt f).1 j hj),
     (ht_mem _ (Or.inr (by have := f.isLt; rw [bvN o!]; unfold VM_HI; omega))).trans (hgf_rt f).2⟩
  refine ⟨t, k1 + k2 + k3, k1 + c2 + k3, o!, o!,
    (st1.trans st2).trans st3, ht_pc, (ht_regs .x2 d! d!).trans hgf_sp,
    (ht_mem (W 0xfe9cb8) (Or.inr d!)).trans hgf_pad, ?_, ⟨ht_vm, ht_rt⟩, ?_⟩
  · intro i hi
    have hhi : 0xfe9cc0 + 8 * i < MEMORY_BYTES := by
      have hlen : ((PairedDisk.pool ++ pre) ++ verifyData).length = 90944 := by
        simp only [lLA, PairedDisk.pool_len, hpre_len, verifyData_length]
      unfold MEMORY_BYTES; omega
    have hsafe : SafeWord (W (0xfe9cc0 + 8 * i)) :=
      Or.inr (by rw [bvN (by unfold MEMORY_BYTES at hhi; omega)]; unfold VM_HI; omega)
    exact (ht_mem _ hsafe).trans (hgf_suf i hi)
  · intro q hq
    have hq' := hq (VM_LO, MEMORY_BYTES) s!
    have hsafe : SafeWord q := by
      rcases hq' with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (by unfold VM_HI MEMORY_BYTES at *; omega)
    exact (ht_mem q hsafe).trans (hgf_out q (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      rcases hq' with hlt | hge
      · exact Or.inl (by unfold VM_LO MB MEM_BASE at *; omega)
      · exact Or.inr hge))
end ShrincsGolfCandidate.S2769.Machine.SignVmBoot
