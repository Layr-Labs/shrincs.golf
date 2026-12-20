-- Modified 2026-12-18 (Yukon, R1: packer route table): `routeTab` (148 words: 37 a route, the sign-extended `lui` operands of the old route code and a zero word) and `RouteTabAt` (the table at 0xfdf000); `PackSpec` takes `RouteTabAt`.
-- Modified 2026-12-18 (Yukon, P7 = X1a + X1b on PR 1016, X1b part: fold table generator in the conversion pad): `foldTab` (RKursatV's 28 generator words) at 0x156c (`convert_tab`), 10 NOPs before the NTT driver; RKursatV's FoldGen.tabCode (public PR 998, submission 61aa268a) moves from the signer end (0x75ec) to 0x156c.
-- Modified 2026-12-18 (Yukon, P7 = X1a + X1b on PR 1016, X1a part: shared conversion stubs): four 4-word conversion heads + one 6-word setup (0x1444..0x149c), digits at 0x149c, return at 0x1568, 38 NOPs before the NTT driver at 0x1604 (`coefConvert_init` new); PiHiker's shared conversion entry (ConvShare, 2026-12-16) ported from our link W2b.
-- Modified 2026-12-16. Share signer coefficient conversion and embed the PR 978 NTT driver.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size.
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.Machine.NttDispatch
import ShrincsGolfCandidate.Match.Machine.StrideRun
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudSearch
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.SearchUP

/-!
# Signer routine contracts for the eighth-nonce search

The batch search runs only on tree 3. Retryable searches stop on exhaustion
and leave the active states intact for deferred opening. The caller repeats
the winning message query once on a fresh success.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Stack and tables -/

/-- `n` free bytes of stack above the memory of the search. -/
def StackMS (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ MS_TAB_END + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
theorem StackMS.ok {s : MachineState} {n : Nat} (h : StackMS s n) : StackOK s n := ⟨h.1, by have := h.2.1; simp only [MS_TAB_END] at this; omega, h.2.2⟩

/-- Legacy image only. HT1 uses eleven rows. F6 fits in the nine rows following it.
The keygen slice starts at word 240 as before. -/
def msOffset (k : Nat) : Nat := if k = 2 then 480 else if k = 6 then 168 else 80 * k
def msCount (k : Nat) : Nat := if k = 1 then 88 else if k = 6 then 72 else 80
def MsTabAt (s : MachineState) (a : Word) (k : Nat) : Prop :=
  ∀ i < msCount k, s.getMem (a + BitVec.ofNat 64 (8 * i)) = msWords.getD (msOffset k + i) 0
/-! ### A chosen tree in memory -/

/-- The chosen tree `x` has the shape `t`, its nonces are in range, and all values are Merkle nodes. -/
def Fit : Tr → VT → Prop
  | .tip r, .low v n _ => InMerkle v ∧ n < r
  | .join _ _ a b, .up v x y _ => InMerkle v ∧ Fit a x ∧ Fit b y
  | _, _ => False
/-- The same for the two children of the root. -/
def FitPair : Tr → VT × VT → Prop
  | .join _ _ a b, p => Fit a p.1 ∧ Fit b p.2
  | _, _ => False

def VTAt (s : MachineState) (heap : Word) : VT → Nat → Prop
  | .low v n _, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ s.getMem (heap + BitVec.ofNat 64 (32 * i + 24)) = BitVec.ofNat 64 n
  | .up v x y _, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ VTAt s heap x (2 * i) ∧ VTAt s heap y (2 * i + 1)
structure PairAt (s : MachineState) (heap : Word) (t : Tr) (p : VT × VT) : Prop where
  fit : FitPair t p
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3

/-- HT inputs stay separate from the heap, including the shallow tips. -/
structure EndsAt (s : MachineState) (l : Nat) (nds : List (List Node)) : Prop where
  len : nds.length = htN l
  size : ∀ lf < htN l, (nds.getD lf []).length = 3
  lt : ∀ lf < htN l, ∀ x ∈ nds.getD lf [], InChain x
  mem : ∀ lf < htN l, ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j))
    ((nds.getD lf []).getD j 0)

def activeOff : Nat → Nat | 0 => 0 | 1 => 1134 | 2 => 2080 | _ => 3214
def activeBase (l : Nat) : Nat := 0x620000 + 32 * activeOff l
structure ActiveAt (s : MachineState) (l : Nat) (a : Active) : Prop where
  len : a.length = htL l
  size : ∀ c < htL l, (a.getD c []).length = htW l
  mem : ∀ c < htL l, ∀ j < htW l, NodeAt s (BitVec.ofNat 64
    (activeBase l + 32 * (c * htW l + j))) ((a.getD c []).getD j 0)

/-- The selected top tree. -/
structure TopTreeAt (s : MachineState) (t3 : Scheme.Top) : Prop where
  pair : PairAt s ADDR_L3_HEAP (htShape 3) t3.pair

/-! ### The search -/

/-- First nonce node of the old msWords image. New F tables use Survive.fTips. -/
def tip0 (k : Nat) : Nat := if k < 4 then htN k else 4 * 2 ^ k
def MsHeaders : Prop := ∀ k < 7, msWords.getD (msOffset k) 0 = BitVec.ofNat 64 (tip0 k) ∧
  msWords.getD (msOffset k + 3) 0 = (if k = 3 then 0#64 else 1#64)

theorem headers : MsHeaders := by unfold MsHeaders; decide +kernel
abbrev RETRY_END : Nat := 0x610000
/-- Search overheads excluding offers, guard steps and HASH. -/
def msCyc : Nat → Nat | 0 => 37041144 | 1 => 38446361 | 2 => 37724995 | 3 => 68491631 | _ => 28617537
def PC : Nat := 100

/-- The trees that are searched: hash context, shape, height, number of the table, second word of the hash blocks. -/
inductive MsCase : Ctx → Tr → Nat → Nat → Nat → Prop
  | ht (l tree : Nat) (nds : List (List Node)) (hl : l < 4) (ht : tree < 2 ^ 64) : MsCase (htCtx l tree nds) (htShape l) (htHeight l) l tree
  | fts (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) (u : Nat) (h4 : 4 ≤ u) (h6 : u ≤ 6) (hp : pos < 2 ^ 40) : MsCase (ftsCtx pos tops ds) (ftsShape u) (u + 3) u pos

/-! ### The joint search of trees 0 to 2 -/

/-- Block of the message call, and the state of the offers. -/
abbrev ADDR_UB : Nat := 0x4900
def ubA (i : Nat) : Word := BitVec.ofNat 64 (ADDR_UB + i)
/-- What `ht_sign` writes before the search in tree `l`: leaf `lf` of tree `tr` of layer `l + 1`, its carry `cr`, its metadata row `m`; offers and refused words left. -/
structure UBAt (s : MachineState) (l tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop l)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64
/-- Metadata row and counting table of the layer above tree `l`. -/
structure UpAt (s : MachineState) (l : Nat) (m : Word) : Prop where
  row : MetaAt s m (l + 1)
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA (l + 1)) (htW (l + 1)) (htV (l + 1))

/-! ### The joint search of the few-time top -/

/-- What `bgs_sign` writes before the search of the few-time top: leaf `lf` of tree `tr` of layer 0, its carry `cr`, metadata row 0 at `m`; `mTop 4` offers. -/
structure UBFAt (s : MachineState) (tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64

/-- Metadata row and counting table of layer 0. -/
structure Up0At (s : MachineState) (m : Word) : Prop where
  row : MetaAt s m 0
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA 0) (htW 0) (htV 0)

/-- At heights zero through two the endpoint and the opening are both chain
values. Only the endpoint participates in equality testing. -/
def FFit : Nat → Tr → VT → Prop
  | 0, .tip r, .low v n mid => InChain v ∧ n < r ∧ InChain mid
  | h + 1, .join _ _ a b, .up v x y mid =>
    (if h ≤ 1 then InChain v ∧ InChain mid else InMerkle v) ∧ FFit h a x ∧ FFit h b y
  | _, _, _ => False
def MidAt (s : MachineState) : VT → Nat → Nat → Prop
  | .low _ _ m, _, i => NodeAt s (BitVec.ofNat 64 (0x70000 + 32 * i)) m
  | .up _ x y m, h, i => (h ≤ 2 → NodeAt s (BitVec.ofNat 64 (0x70000 + 32 * i)) m) ∧
      MidAt s x (h - 1) (2 * i) ∧ MidAt s y (h - 1) (2 * i + 1)
structure PairFAt (s : MachineState) (heap : Word) (u : Nat) (p : VT × VT) : Prop where
  fit : match ftsShape u with
    | .join _ _ a b => FFit (u + 2) a p.1 ∧ FFit (u + 2) b p.2
    | _ => False
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3
  mids : MidAt s p.1 (u + 2) 2 ∧ MidAt s p.2 (u + 2) 3

def fCost (u : Nat) : Nat := mTop 4 + (ftsShape u).lazyHard ftsWeight (u + 3)
/-- Search and owner calls run under the controller spill frame.
The highest 320 bytes of stack suffice for the complete nested call. -/
def SFit.stack (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 16 = 0 ∧ 0xf9fec0 + n ≤ (s.getReg .x2).toNat ∧
    (s.getReg .x2).toNat ≤ 0xfa0000

/-! ### One tree -/

/-- Own cycles of the leaves of a tree, and all its blocks. -/
def trCyc (l : Nat) : Nat := nGrps l * 1098550 + 1000
def trBl (l : Nat) : Nat := nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13) +
  if l = 3 then (htShape l).hard else (htShape l).lazyHard (fun _ => 1) (htHeight l)

/-! ### `bgs_sign` -/

/-- Nonce of tree `t` (layers 0 to 3, then the few-time top): small digit `4 + t`, at `0x1a20 + 8 t`. -/
def NonceAt (s : MachineState) (t n : Nat) : Prop := s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 n

structure FtsInMem (s : MachineState) (gd : GoodDigest) (f : FtsOut) : Prop where
  guard : NodeAt s (BitVec.ofNat 64 (slotA 0)) f.guard
  edges : ∀ i < 46, NodeAt s (BitVec.ofNat 64 (slotA (1 + i))) (f.edges.getD i 0)
  path : ∀ k < gd.pos.uLog, NodeAt s (BitVec.ofNat 64 (mnodeA k)) (f.path.getD k 0)
  nonce : NonceAt s 4 f.nonce

/-- The additional winning read is charged to the caller. -/
def SG_D : Nat := 32 * (2047 * 125) + 64 * 2048 + 10000
def BG_BASE : Nat := 896540 - 40 * 64 - 3072 - (1024 - D_CALLS)
/-! ### `ht_sign` -/

/-- What layer `l` leaves in memory. The sibling leaf is sent as `rem`; layer 3 also writes its top node, to slot 36. -/
structure LayerInMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1
  chains : ∀ c < htL l, NodeAt s (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (o.chains.getD c 0)
  path : ∀ j < pathLen l (p.leafAt l) - 1, NodeAt s (BitVec.ofNat 64 (mnodeA (laySlot p l + j))) (o.path.getD (j + 1) 0)

/-! ### `pack_sig` -/

/-- What `pack_sig` reads: salt, counters, carried parts, chains, nonces, and the 36 sent nodes `nds`. -/
structure PackMem (s : MachineState) (p : ParsedSig) (nds : List Node) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 SALT_HI).setWidth 64
  ctr : ∀ l < 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (if h : l < 4 then p.ctr ⟨l, h⟩ else 0)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, NonceAt s t (p.non t)
  nodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)

/-- Slot order and wire order differ. The high digits use the inverse
permutation and the odd part of each slot's modulus. -/
def PackFields (p : ParsedSig) (gd : GoodDigest) (nds : List Node) : Prop :=
  (∀ j : Fin N_MERKLE, p.hi j = highOf gd.pos nds j.val) ∧ p.stream = streamOf gd.pos nds

theorem packFields_mkSig (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat → LayerOut) :
    PackFields (mkSig r gd.pos f o) gd (sentNodes f o) :=
  ⟨fun _ => rfl,rfl⟩

/-- Yukon R1: the packer's route operands, one word per slot (the sign-extended `lui` operand of
the old route code), 36 slots and a zero word per route (37 words a route).  The start-up copies
them from the packed data segment to `0xfdf000` (below the generated region); nothing writes there
afterwards. -/
def routeTab : List Nat := [
  30244864, 85196800, 169984000, 226820096, 293666816, 360775680, 423755776, 486801408,
  549978112, 613416960, 677380096, 767852544, 847253504, 893517824, 964755456, 1027735552,
  1111711744, 1153957888, 1217396736, 1281359872, 1380294656, 1434517504, 1501626368, 1564606464,
  1644412928, 1690828800, 1754267648, 1818230784, 1904541696, 1988104192, 2034368512, 2105606144,
  18446744071583170560, 18446744071662878720, 18446744071709392896, 18446744071772831744, 0, 30244864, 289538048, 85196800,
  169984000, 226820096, 360775680, 427884544, 490864640, 553910272, 617086976, 680525824,
  811597824, 767852544, 914362368, 964755456, 1027735552, 1111711744, 1153957888, 1217396736,
  1281359872, 1380294656, 1434517504, 1501626368, 1564606464, 1644412928, 1690828800, 1754267648,
  1818230784, 1904541696, 1988104192, 2034368512, 2105606144, 18446744071583170560, 18446744071662878720, 18446744071709392896,
  18446744071772831744, 0, 30244864, 289538048, 85196800, 169984000, 226820096, 360775680,
  427884544, 490864640, 553910272, 617086976, 680525824, 811597824, 767852544, 914362368,
  960626688, 1031864320, 1161953280, 1111711744, 1221066752, 1284505600, 1415577600, 1380294656,
  1501626368, 1568735232, 1698824192, 1644412928, 1757937664, 1821376512, 1952448512, 1904541696,
  2055213056, 2105606144, 18446744071583170560, 18446744071662878720, 18446744071709392896, 18446744071772831744, 0, 30244864,
  289538048, 356646912, 85196800, 169984000, 226820096, 427884544, 494993408, 557973504,
  621019136, 684195840, 814743552, 878706688, 767852544, 981471232, 1031864320, 1161953280,
  1111711744, 1221066752, 1284505600, 1415577600, 1380294656, 1501626368, 1568735232, 1698824192,
  1644412928, 1757937664, 1821376512, 1952448512, 1904541696, 2055213056, 2105606144, 18446744071583170560,
  18446744071662878720, 18446744071709392896, 18446744071772831744, 0]

theorem routeTab_length : routeTab.length = 148 := rfl

/-- The route table at `0xfdf000` (Yukon R1). -/
def RouteTabAt (s : MachineState) : Prop :=
  ∀ i < 148, s.getMem (BitVec.ofNat 64 (0xfdf000 + 8 * i)) = BitVec.ofNat 64 (routeTab.getD i 0)

theorem RouteTabAt.keep {s t : MachineState} (h : RouteTabAt s)
    (m : ∀ a : Word, 0xfdf000 ≤ a.toNat → a.toNat < 0xfdf4a0 → t.getMem a = s.getMem a) :
    RouteTabAt t := fun i hi =>
  (m _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (h i hi)

theorem RouteTabAt.frame {s t : MachineState} {rs : List (Nat × Nat)} (h : RouteTabAt s)
    (m : MemEqOutside rs s t) (hr : ∀ r ∈ rs, r.2 ≤ 0xfdf000 ∨ 0xfdf4a0 ≤ r.1) : RouteTabAt t :=
  h.keep fun a lo hi => m a fun r hr' => by
    rcases hr r hr' with h1 | h1
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

/-- The signer supplies the linked image and the address of the packer.
The output interval is [80, 2834). The remaining writes are private scratch. -/
def PackSpec (image : Image) (entry : Word) : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest),
    s.pc = entry → Encodable p → (∀ x ∈ nds, InMerkle x) → PackFields p gd nds →
    Survive.RodataAt s → RouteTabAt s → PackMem s p nds → DigestInMem s gd → SFit.stack s 80 →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(80,80+S_BYTES),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p

theorem PackSpec.mkSig_run {image : Image} {entry : Word} (h : PackSpec image entry)
    (s : MachineState) (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat → LayerOut)
    (pc : s.pc = entry) (ok : Encodable (mkSig r gd.pos f o))
    (valid : ∀ x ∈ sentNodes f o, InMerkle x) (ro : Survive.RodataAt s) (route : RouteTabAt s)
    (mem : PackMem s (mkSig r gd.pos f o) (sentNodes f o))
    (dig : DigestInMem s gd) (sp : SFit.stack s 80) :
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(80,2834),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 2754 = encodeSig (mkSig r gd.pos f o) :=
  h s _ _ gd pc ok valid (packFields_mkSig r gd f o) ro route mem dig sp

/-- Legacy contract scoped to the old PackP implementation. -/
def PackP.PackSpec : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest), s.pc = SG_PC_pack_sig → Encodable p → (∀ x ∈ nds, InMerkle x) →
    (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) → p.stream = streamOf gd.pos nds → RodataAt s → PackMem s p nds → DigestInMem s gd →
    StackMS s 80 → (s.getReg .x2).toNat ≤ RO_MS →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ Ret s t callerClob [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p

/-! ### Survive cycle sheet
The component search caps come from Bud.hard_vals. The linked budget
uses the transform and fresh or cached tree allowances in SFit. -/
def SG_TRY : Nat := SFit.attempt

namespace SFit

end SFit

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- After the transform, jump over the callable coefficient PRF and its return.
The caller supplies the remaining signer text and private data. -/
abbrev coefPrfEntry : Word := 0x13e0#64
abbrev bodyEntry : Word := 0x1440#64

def driver (body : List (BitVec 32)) :=
  0x0640006f#32 :: (TreeField.prfCode ++ (0x00008067#32 :: body))

def signImage (body : List (BitVec 32)) (extra : List Byte) : Image :=
  signWithNTT Ntt.code (driver body) Ntt.data (extra ++ fTables)

variable (body : List (BitVec 32)) (extra : List Byte)

theorem coefPrf_code : CodeAt (signImage body extra) coefPrfEntry TreeField.prfCode := by
  refine ⟨by decide, by decide, ?_, ⟨0x00008067#32 :: body, rfl⟩⟩
  rw [show TreeField.prfCode.length = 23 by rfl]
  decide

theorem coefPrf_ret :
    CodeAt (signImage body extra) (coefPrfEntry + 92#64) [0x00008067#32] :=
  ⟨by decide, by decide, by decide, ⟨body, rfl⟩⟩

theorem linked (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0) :
    let im := signImage body extra
    CodeAt im 0x1004#64 Ntt.code ∧ im.data.take Ntt.data.length = Ntt.data ∧
    0xfa2660 ≤ dataBase im ∧ dataBase im + 74624 + extra.length = RO_SEARCH_F ∧
    im.data.drop (74624 + extra.length) = fTables ++ signDataSections.flatMap Prod.snd := by
  have a := ntt_f_layout Ntt.code (driver body) Ntt.data extra Ntt.code_length Ntt.data_length he ha
  have len : (extra ++ fTables).length = extra.length + 1728 := by
    rw [List.length_append, fTables_length]
  have b := ntt_layout Ntt.code (driver body) Ntt.data (extra ++ fTables)
    Ntt.code_length Ntt.data_length (by omega) (by omega)
  exact ⟨a.1, b.2.1, a.2⟩

/-- Exact bytes before instantiating the remaining body and private tables. -/
theorem sign_byteSize :
    (signImage body extra).byteSize = 127504 + 4 * body.length + extra.length := by
  have hw : offerBytes.length = 32 := by rfl
  change 4 * (0x3dc0006f#32 :: (Ntt.code ++ driver body)).length +
    (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
  simp only [driver, List.length_cons, List.length_append, List.length_replicate,
    Ntt.code_length, Ntt.data_length, show TreeField.prfCode.length = 23 by rfl,
    fTables_length, hw, verifyData_length]
  omega

theorem sign_valid (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 127504 + 4 * body.length + extra.length < MAX_PROGRAM_BYTES) :
    (signImage body extra).Valid ⟨2754⟩ layout69 := by
  refine ⟨by rw [sign_byteSize]; exact hb, ?_, by decide⟩
  have h := (linked body extra he ha).2.2.1
  intro b mem
  simp only [layoutBuffers, layout69, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨by decide, Nat.le_trans (by decide) h⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Link
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Four four-word entry heads jump to one six-word setup, the shared digit loop and its return
(PiHiker's ConvShare; Yukon X1a). After the return come RKursatV's fold table generator (`foldTab`,
Yukon X1b) and ten never-executed NOPs, then the relocated NTT startup driver. -/
abbrev coefConvertEntry (l : Fin 4) : Word := TreeField.sharedEntry l
abbrev mainEntry : Word := 0x1824#64

/-- RKursatV's fold table generator (`FoldGen.tabCode`, public PR 998, submission 61aa268a), word for
word: FoldGen imports this file, so `SparseTree.convert_tab_at` identifies the two by `rfl`. -/
def foldTab : List (BitVec 32) := [
  0x00900713#32, 0x00015283#32, 0x00210113#32, 0x00052023#32, 0x00450513#32, 0x00003337#32, 0x5c030313#32, 0x00060393#32,
  0x00000e13#32, 0x02de7e33#32, 0x001e0e13#32, 0x00f2fe93#32, 0x01de0e33#32, 0x00fe7e13#32, 0x0042d293#32, 0x01cf1eb3#32,
  0x01d36333#32, 0x03fe0eb3#32, 0x006e8eb3#32, 0x01d52023#32, 0x00450513#32, 0xfff38393#32, 0xfc0396e3#32, 0xfff70713#32,
  0xfa0712e3#32, 0x00052023#32, 0x00450513#32, 0x00008067#32]

theorem foldTab_length : foldTab.length = 28 := rfl

def conversionPost (body : List (BitVec 32)) :=
  foldTab ++ (List.replicate 10 0x00000013#32 ++ (NttBoot.driver 0xcf1ff06f#32 ++ body))

def conversionShared (body : List (BitVec 32)) :=
  TreeField.conversionDigitCode ++ (0x00008067#32 :: conversionPost body)

def conversionBlock (l : Fin 4) (tail : List (BitVec 32)) :=
  TreeField.shortHead l ++ tail

def conversions (body : List (BitVec 32)) :=
  0x3e40006f#32 :: conversionBlock 0 (conversionBlock 1 (conversionBlock 2
    (conversionBlock 3 (TreeField.shortInit ++ conversionShared body))))

def convertImage (body : List (BitVec 32)) (extra : List Byte) :=
  signImage (conversions body) extra

variable (body : List (BitVec 32)) (extra : List Byte)

theorem conversions_length : (conversions body).length = 249 + body.length := by
  have headLen (l : Fin 4) : (TreeField.shortHead l).length = 4 := rfl
  have initLen : TreeField.shortInit.length = 6 := rfl
  simp only [conversions, conversionBlock, conversionShared, conversionPost,
    List.length_cons, List.length_append, List.length_replicate,
    headLen, initLen, TreeField.conversion_digit_length, foldTab_length, NttBoot.driver_length]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_code (l : Fin 4) :
    CodeAt (convertImage body extra) (coefConvertEntry l) (TreeField.shortHead l) := by
  fin_cases l
  · exact ⟨by decide, by decide, by decide, ⟨conversionBlock 1 (conversionBlock 2
      (conversionBlock 3 (TreeField.shortInit ++ conversionShared body))), rfl⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨conversionBlock 2
      (conversionBlock 3 (TreeField.shortInit ++ conversionShared body)), rfl⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨conversionBlock 3 (TreeField.shortInit ++ conversionShared body), rfl⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨TreeField.shortInit ++ conversionShared body, rfl⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_init :
    CodeAt (convertImage body extra) 0x1484 TreeField.shortInit :=
  ⟨by decide, by decide, by decide, ⟨conversionShared body, rfl⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_digits :
    CodeAt (convertImage body extra) 0x149c TreeField.conversionDigitCode :=
  ⟨by decide, by decide, by decide, ⟨0x00008067#32 :: conversionPost body, rfl⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_ret :
    CodeAt (convertImage body extra) 0x1568 [0x00008067#32] :=
  ⟨by decide, by decide, by decide, ⟨conversionPost body, rfl⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem convert_tab :
    CodeAt (convertImage body extra) 0x156c foldTab :=
  ⟨by decide, by decide, by decide,
    ⟨List.replicate 10 0x00000013#32 ++ (NttBoot.driver 0xcf1ff06f#32 ++ body), rfl⟩⟩

set_option maxRecDepth 8000 in
theorem convert_driver :
    CodeAt (convertImage body extra) 0x1604 (NttBoot.driver 0xcf1ff06f#32) :=
  ⟨by decide, by decide, by decide, ⟨body, rfl⟩⟩

set_option maxRecDepth 4096 in
theorem main_code (h : body.length < 2 ^ 32) :
    CodeAt (convertImage body extra) mainEntry body :=
  ⟨by decide, by decide, by change 0x1824 + 4 * body.length < 2 ^ 64; omega, List.prefix_refl _⟩

theorem convert_byteSize :
    (convertImage body extra).byteSize = 128500 + 4 * body.length + extra.length := by
  rw [convertImage, sign_byteSize, conversions_length]
  omega

theorem convert_valid (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 128500 + 4 * body.length + extra.length < MAX_PROGRAM_BYTES) :
    (convertImage body extra).Valid ⟨2754⟩ layout69 := by
  apply sign_valid _ _ he ha
  rw [conversions_length]
  omega

open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

private theorem skip {im : Image} {pc : Word} {w : BitVec 32}
    (hc : CodeAt im pc [w]) (d : BitVec 21)
    (hd : decodeInstruction w = some (.base (.JAL .x0 d)))
    (s : MachineState) (hp : s.pc = pc) :
    Steps im s 1 1 (s.setPC (pc + signExtend21 d)) := by
  have hf := (CodeAt.fetch_at hc 0 w rfl s (hp.trans (BitVec.add_zero pc).symm)).trans hd
  have hs := Steps.of_j hf
  rwa [hp] at hs

/-- The three entry jumps bypass NTT, PRF and conversion code with no
register or memory effects. -/
theorem main_run (s : MachineState) (hp : s.pc = 0x1000#64) :
    Steps (convertImage body extra) s 3 3 (s.setPC mainEntry) := by
  have h0 : CodeAt (convertImage body extra) 0x1000#64 [0x3dc0006f#32] :=
    ⟨by decide, by decide, by decide, ⟨Ntt.code ++ driver (conversions body), rfl⟩⟩
  have h1 : CodeAt (convertImage body extra) 0x13dc#64 [0x0640006f#32] :=
    ⟨by decide, by decide, by decide, ⟨TreeField.prfCode ++ (0x00008067#32 :: conversions body), rfl⟩⟩
  have h2 : CodeAt (convertImage body extra) bodyEntry [0x3e40006f#32] :=
    ⟨by decide, by decide, by decide, ⟨(conversions body).tail, rfl⟩⟩
  have a := skip h0 0x3dc#21 rfl s hp
  have b := skip h1 100#21 rfl (s.setPC 0x13dc#64) rfl
  have c := skip h2 996#21 rfl (s.setPC bodyEntry) rfl
  exact (a.trans b).trans c

end ShrincsGolfCandidate.S2769.Machine.Survive.Link
