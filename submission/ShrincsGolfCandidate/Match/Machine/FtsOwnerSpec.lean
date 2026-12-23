-- Modified 2026-12-18 by Kasimir. Account for the new path moduli, storage and list bounds.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
set_option debug.skipKernelTC true

/-! # Owner loop inputs and outputs

Round 14 reads the one shared difference row. Rounds 1 to 13 read
precomputed merges. Round 0 produces eight pairs per owner and leaves
the three initial edge slots for the successful eighth search.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- Tops of a round, 64 bytes per owner. -/
def TopsAt (s : MachineState) (a : Nat) (tops : List (Node × Node)) : Prop :=
  ∀ i < tops.length, NodeAt s (BitVec.ofNat 64 (a + 64 * i)) (tops.getD i 0).1 ∧ NodeAt s (BitVec.ofNat 64 (a + 64 * i + 32)) (tops.getD i 0).2
/-- All 1,024 possible round-one octets fit below the HT heap. -/
def RowAt (s : MachineState) (r : Nat) (mg : List (List Node)) : Prop :=
  1 ≤ r → r < 14 → ∀ t < mg.length, ∀ j < 8,
    NodeAt s (BitVec.ofNat 64 (0xb0000 + 256 * t + 32 * j)) ((mg.getD t []).getD j 0)

def SeedsAt (s : MachineState) (seeds : List Node) : Prop :=
  ∀ i < 2048, W2At s (BitVec.ofNat 64 (0x50000 + 16 * i)) (seeds.getD i 0).toNat ∧
    (seeds.getD i 0).toNat < 2 ^ 128

def ownerPairs (r : Nat) : Nat := if r = 0 then 8 else 1
def ownerBase (dst r ow : Nat) : Nat := dst + 64 * ownerPairs r * ow
def edgeStart (r : Nat) : Nat := if r = 0 then 3 else ftsEdgeOff r

def edgeRange (r : Nat) : List (Nat × Nat) :=
  [(slotA (1 + edgeStart r), slotA (1 + ftsEdgeOff r + roundL r)),
   if r = 14 then (slotA 0, slotA 1) else (0, 0)]

/-- A round-one lookup recovers the owner even across the 256-owner boundary. -/
theorem round1_lookup {U ow lf : Nat} (hu : U = 16 ∨ U = 32 ∨ U = 64)
    (ho : ow < nOwners U 1) (hl : lf < 16) :
    smGroup 1 ow lf < smGroups U 1 ∧ smGroups U 1 ≤ 1024 ∧
    smGroup 1 ow lf % 512 = child 1 ow lf ∧ smLaneAt 1 ow < 8 ∧
    smOwnerAt 1 (smGroup 1 ow lf) (smLaneAt 1 ow) = ow ∧
    smGroup 1 ow lf % 16 = lf := by
  simp only [smGroup, smGroups, smLaneAt, CodeW.lane1, smOwnerAt, child, nOwners, roundL,
    if_pos (by decide : 1 < (2 : Nat)), if_neg (by decide : ¬ 1 = (0 : Nat)), ite_true,
    Nat.reducePow] at *
  omega

theorem owner_room {U : Nat} (hu : U = 16 ∨ U = 32 ∨ U = 64) :
    ∀ r < 15, ownerPairs r * nOwners U r ≤ 512 ∧
      0xb0000 + 256 * smGroups U r ≤ 0xf0000 ∧
      edgeStart r ≤ ftsEdgeOff r + roundL r ∧ ftsEdgeOff r + roundL r ≤ 46 := by
  rcases hu with rfl | rfl | rfl <;> decide +kernel

/-- The non-active owners of the same round need their own book too. -/
def ownerDigits (gd : GoodDigest) (r ow : Nat) :=
  if h : r < 15 then CodeW.digitsAt gd.pos.U ow r (gd.ch.wd ⟨r,h⟩).val else []

theorem owner_digits (gd : GoodDigest) (r : Nat) :
    ownerDigits gd r (gd.owner r) = gd.ch.digitsAt gd.pos.U r := rfl

theorem owner_caps (gd : GoodDigest) (r ow : Nat) (hr : r < 15) :
    (ownerDigits gd r ow).length = (CodeW.capsAt gd.pos.U ow r).length ∧
    (ownerDigits gd r ow).sum = roundE r ∧
    ∀ d < (ownerDigits gd r ow).length,
      (ownerDigits gd r ow).getD d 0 ≤ CodeW.capAt gd.pos.U ow r d := by
  obtain ⟨len, h⟩ := CodeW.wordsAt_ok gd.pos.U ow r hr
  apply h
  have ht := (gd.ch.wd ⟨r, hr⟩).isLt
  simp only [ownerDigits, dif_pos hr, CodeW.digitsAt]
  rw [List.getD_eq_getElem _ _ (by rw [len]; exact ht)]
  exact List.getElem_mem _

def ownerBook (U r ow : Nat) : Nat :=
  if r = 0 then Survive.RO_F_R0 else if r = 1 then
    if U = 16 then
      if smLaneAt 1 ow < 3 then Survive.RO_F_R1_SYN else Survive.RO_F_R1_RAW
    else Survive.RO_F_R1_WIDE
  else if r = 14 then Survive.RO_F_R14 else Survive.RO_F_MID

theorem owner_book_room {r k : Nat} (U ow : Nat) (hk : k < roundN r) :
    ownerBook U r ow % 16 = 0 ∧ Survive.RO_F_MID ≤ ownerBook U r ow ∧
    ownerBook U r ow + 4*k + 4 ≤ Survive.RO_TOP_LIMIT := by
  unfold ownerBook roundN at *
  split_ifs at * <;> simp only [Survive.RO_F_R0, Survive.RO_F_R1_SYN,
    Survive.RO_F_R1_RAW, Survive.RO_F_R1_WIDE, Survive.RO_F_R14, Survive.RO_F_MID,
    Survive.RO_TOP_LIMIT] <;> exact ⟨by decide, by decide, by omega⟩

/-- Leaves, guards and joins below the stopping level. Round one
uses the larger U16 raw allowance for this common upper bound. -/
def ownB (r : Nat) : Nat := if r = 0 then 144 else if r = 1 then 186 else if r < 14 then 102 else 136

def roundOneB (U ow : Nat) :=
  16 * CodeW.capAt U ow 1 3 + 8 + 8 * CodeW.capAt U ow 1 2 + 4 +
  4 * CodeW.capAt U ow 1 1 + 2 + 2 * CodeW.capAt U ow 1 0

theorem round_one_cost (U ow : Nat) :
    roundOneB U ow = (if U = 16 then if smLaneAt 1 ow < 3 then 184 else 186 else 152) ∧
    roundOneB U ow ≤ ownB 1 := by
  simp only [roundOneB, CodeW.capAt, CodeW.capsAt, smLaneAt, ite_true]
  split_ifs <;> decide

theorem owner_counts :
    ownB 0 = 16 + 16 * cap 0 3 ∧
    (∀ r < 14, 2 ≤ r → ownB r = 8 * cap r 2 + 4 + 4 * cap r 1 + 2 + 2 * cap r 0) ∧
    ownB 14 = 4 * cap 14 2 + 4 * cap 14 1 + 2 + 2 * cap 14 0 ∧
    D_CALLS + 64 * ownB 0 + 512 * ownB 1 + 12 * 512 * ownB 2 + 512 * ownB 14 +
      1024 * 8 + 12 * 512 * 8 ≤ BG_BASE := by
  refine ⟨rfl, by decide, rfl, by decide⟩

def OwnerDigs (s : MachineState) (gd : GoodDigest) (r ow : Nat) : Prop :=
  ∀ d < (ownerDigits gd r ow).length,
    s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8*d)) =
      BitVec.ofNat 64 ((ownerDigits gd r ow).getD d 0)

/-- `bgs_build_owner`: owner `ow` of round `r`, in `F` steps and at most `B r` compressions; with `act` it also saves what the target opens. -/
def OwnerSpec (F : Nat) (B : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (_ : s.pc = SG_PC_bgs_build_owner) (seeds : List Node) (gd : GoodDigest) (r ow src dst : Nat)
    (tops : List (Node × Node)) (mg : List (List Node)) (act : Bool) (_ : r < 15) (_ : ow < nOwners gd.pos.U r) (_ : Survive.RodataAt s) (_ : DigestInMem s gd)
    (_ : r = 14 → SeedsAt s seeds) (_ : OwnerDigs s gd r ow) (_ : (src = 0xa0000 ∨ src = 0xa8000) ∧
      (if r = 0 then dst = 0xc0000 else src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000))
    (_ : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops) (_ : mg.length = smGroups gd.pos.U r) (_ : RowAt s r mg) (_ : SFit.stack s 144)
    (_ : s.getReg .x10 = BitVec.ofNat 64 r) (_ : s.getReg .x11 = BitVec.ofNat 64 ow) (_ : s.getReg .x12 = BitVec.ofNat 64 src)
    (_ : s.getReg .x13 = if act then BitVec.ofNat 64 (gd.ch.leaf r) else -1) (_ : s.getReg .x14 = BitVec.ofNat 64 (ownerBase dst r ow)),
    SimRun signImage s (ftsOwnerM gd.pos.U seeds gd.pos.nat r tops mg (gd.ch.leaf r) (ownerDigits gd r ow) ow) F (fun t o c =>
      Ret s t callerClob ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (ownerBase dst r ow, ownerBase dst r (ow + 1)), stk s 144] ++
        if act then edgeRange r else []) ∧
      o.1.length = ownerPairs r ∧ TopsAt t (ownerBase dst r ow) o.1 ∧
      (act → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
        ∀ d < roundL r - (if r = 0 then 3 else 0),
          NodeAt t (BitVec.ofNat 64 (slotA (1 + edgeStart r + d))) (o.2.2.getD d 0)) ∧
      Cost c 11000 (B r))

end ShrincsGolfCandidate.S2769.Machine

/-! # F joint search

Track the saved openings and the endpoints through arbitrary oracle paths.
The three guard levels use the chain range, including the high bit.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

def Good (k : Nat) (v m : Node) : Prop :=
  if k ≤ 2 then InChain v ∧ InChain m else InMerkle v

def Finishes (c : Ctx) : Prop :=
  ∀ k i a, PathInv (fun p : Node × Node => Good k p.1 p.2) (c.finish k i a)

theorem chain_range (a : BitVec 256) : InChain (chainNodeOf a) := by
  have e := (a.extractLsb' 0 121).isLt
  have h := Nat.mod_lt (a.extractLsb' 128 64).toNat (show HI_A > 0 by decide)
  unfold InChain CHAIN_RADIX chainNodeOf
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_le _ _).trans_lt (by omega)

theorem run_range (pos ow d idx : Nat) : ∀ st n x, InChain x →
    PathInv InChain (ftsChainM pos 0 ow d idx st n x)
  | _, 0, _, h => h
  | st, n+1, _, _ => by
    rw [ftsChainM]
    exact fun a => run_range pos ow d idx (st+1) n _ (chain_range a)

theorem saved (pos ow d idx e : Nat) (a : BitVec 256) :
    PathInv (fun p : Node × Node => InChain p.1 ∧ InChain p.2)
      (ftsChainSaveM 16 pos 0 ow d idx e (chainNodeOf a)) := by
  unfold ftsChainSaveM
  refine PathInv.bind (run_range _ _ _ _ _ _ _ (chain_range a)) fun m hm => ?_
  exact PathInv.bind (run_range _ _ _ _ _ _ _ hm) fun v hv => ⟨hv, hm⟩

theorem finishes (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    Finishes (ftsCtx pos tops ds) := by
  intro k i a
  match k with
  | 0 => exact saved ..
  | 1 => exact saved ..
  | 2 => exact saved ..
  | k+3 =>
    simp only [ftsCtx, Good, if_neg (by omega : ¬ k + 3 ≤ 2)]
    exact inM a

theorem up {c : Ctx} (h : Finishes c) (K l tree lf : Nat) : Finishes (upCtx c K l tree lf) := h

theorem path_ask {c : Ctx} (h : Finishes c) {k i : Nat} {l r : PSt} {p : Nat × Nat} :
    PathInv (fun e : PEnt => Good k e.v e.mid ∧ e.li = p.1 ∧ e.ri = p.2) (askP c k i l r p) := by
  unfold askP
  refine PathInv.bind (P := fun _ => True) (fun _ => trivial) fun a _ => ?_
  refine PathInv.bind (h _ _ a) ?_
  rintro ⟨v,m⟩ hvm
  exact ⟨hvm, rfl, rfl⟩

theorem path_tip {c : Ctx} (h : Finishes c) {i n : Nat} :
    PathInv (fun e : PEnt => Good 0 e.v e.mid) (tipP c 0 i n) := by
  unfold tipP
  refine PathInv.bind (P := fun _ => True) (fun _ => trivial) fun a _ => ?_
  refine PathInv.bind (h _ _ a) ?_
  rintro ⟨v,m⟩ hvm
  exact hvm

/-- The state height is the number of edges above an eighth. -/
def Valid : Nat → Tr → PSt → Prop
  | 0, .tip r, .tip es => es.length ≤ r ∧ ∀ e ∈ es, Good 0 e.v e.mid
  | k+1, .join _ _ tl tr, .join es l r _ q =>
    (∀ e ∈ es, Good (k+1) e.v e.mid ∧ e.li < l.es.length ∧ e.ri < r.es.length) ∧
    (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧ Valid k tl l ∧ Valid k tr r
  | _, _, _ => False

theorem pick : ∀ {k : Nat} {t : Tr} {st : PSt} {j : Nat},
    Valid k t st → j < st.es.length → FFit k t (st.pick j)
  | 0, .tip _, .tip _, _, h, hj =>
    ⟨(h.2 _ (getD_mem hj)).1, hj.trans_le h.1, (h.2 _ (getD_mem hj)).2⟩
  | k+1, .join .., .join .., _, h, hj => by
    obtain ⟨a,b,c⟩ := h.1 _ (getD_mem hj)
    refine ⟨?_, pick h.2.2.1 b, pick h.2.2.2 c⟩
    simp only [Good, Nat.succ_le_succ_iff] at a
    exact a
  | 0, .join .., _, _, h, _ => h.elim
  | 0, .tip _, .join .., _, h, _ => h.elim
  | _+1, .tip _, _, _, h, _ => h.elim
  | _+1, .join .., .tip _, _, h, _ => h.elim

def Next (k : Nat) (t : Tr) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ st, Valid k t st → PathInv (fun y => Valid k t y.2 ∧ st.es.length ≤ y.2.es.length) (nx st)

structure Half (k : Nat) (tl tr : Tr) (h h' : HalfP) : Prop where
  l : Valid k tl h'.l
  r : Valid k tr h'.r
  ll : h.l.es.length ≤ h'.l.es.length
  rr : h.r.es.length ≤ h'.r.es.length
  q : ∀ p ∈ h'.q, p.1 < h'.l.es.length ∧ p.2 < h'.r.es.length

theorem fill_valid {k b : Nat} {tl tr : Tr} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : Next k tl nl) (hr : Next k tr nr) : ∀ (f : Nat) (g h : HalfP), Half k tl tr g h →
    PathInv (fun y => Half k tl tr g y.2) (fillP b nl nr f h)
  | 0, _, _, w => w
  | f + 1, g, h, w => by
    rw [fillP]
    split_ifs with h1 h2
    · exact w
    · refine PathInv.bind (hl h.l w.l) fun y hy => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only at hy ⊢
      split_ifs
      · exact fill_valid hl hr f g _ ⟨hy.1, w.r, w.ll.trans hy.2, w.rr, fun p hp => newP_lt hp⟩
      · exact ⟨hy.1, w.r, w.ll.trans hy.2, w.rr, fun p hp => ⟨(w.q p hp).1.trans_le hy.2, (w.q p hp).2⟩⟩
    · refine PathInv.bind (hr h.r w.r) fun y hy => ?_
      obtain ⟨ok, r'⟩ := y
      dsimp only at hy ⊢
      split_ifs
      · exact fill_valid hl hr f g _ ⟨w.l, hy.1, w.ll, w.rr.trans hy.2, fun p hp => newP_lt hp⟩
      · exact ⟨w.l, hy.1, w.ll, w.rr.trans hy.2, fun p hp => ⟨(w.q p hp).1, (w.q p hp).2.trans_le hy.2⟩⟩

theorem next_valid (c : Ctx) (hc : Finishes c) : ∀ (t : Tr) (k i : Nat), Next k t (nextP c t k i)
  | .tip r, 0, i, .tip es, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind (path_tip hc) fun e he => ?_
      refine ⟨⟨by simp only [List.length_append, List.length_singleton]; omega, fun x hx => ?_⟩, by simp [PSt.es]⟩
      rcases List.mem_append.1 hx with h | h
      · exact w.2 x h
      · rw [List.mem_singleton.1 h]; exact he
    · exact ⟨w, le_rfl⟩
  | .join b n tl tr, k+1, i, .join es l r s q, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind (fill_valid (next_valid c hc tl k _) (next_valid c hc tr k _) _ ⟨l, r, s, q⟩ ⟨l, r, s, q⟩ ⟨w.2.2.1, w.2.2.2, le_rfl, le_rfl, w.2.1⟩) fun y hy => ?_
      obtain ⟨ok, hh⟩ := y
      dsimp only at hy ⊢
      have old : ∀ e ∈ es, Good (k+1) e.v e.mid ∧ e.li < hh.l.es.length ∧ e.ri < hh.r.es.length := fun e he =>
        ⟨(w.1 e he).1, (w.1 e he).2.1.trans_le hy.ll, (w.1 e he).2.2.trans_le hy.rr⟩
      split
      · rename_i p q' hq
        refine PathInv.bind (path_ask hc) fun e he => ?_
        have hp := hy.q p (by rw [hq]; exact List.mem_cons_self ..)
        refine ⟨⟨fun x hx => ?_, fun x hx => hy.q x (by rw [hq]; exact List.mem_cons_of_mem _ hx), hy.l, hy.r⟩, by simp [PSt.es]⟩
        rcases List.mem_append.1 hx with h | h
        · exact old x h
        · rw [List.mem_singleton.1 h]; exact ⟨he.1, he.2.1 ▸ hp.1, he.2.2 ▸ hp.2⟩
      · exact ⟨⟨old, hy.q, hy.l, hy.r⟩, le_rfl⟩
    · exact ⟨w, le_rfl⟩
  | .tip _, _+1, _, _, w => w.elim
  | .tip _, 0, _, .join .., w => w.elim
  | .join .., 0, _, _, w => w.elim
  | .join .., _+1, _, .tip _, w => w.elim

theorem offered (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) :
    ∀ (ps : List (Nat × Nat)) (n j : Nat),
      PathInv (fun o => ∀ p a, o = .inl (some (p, a)) → p ∈ ps) (offP c A k l r ps n j)
  | [], _, _ => fun _ _ h => by cases h
  | q :: ps, n, j => by
    rw [offP]
    refine PathInv.bind (P := fun _ => True) (fun _ => trivial) fun a _ => ?_
    split
    · exact fun _ _ h => by cases h; exact List.mem_cons_self
    split
    · exact fun _ _ h => by cases h
    · exact PathInv.mono (offered c A k l r ps _ _) fun _ h p a e => List.mem_cons_of_mem _ (h p a e)

theorem try_fit {c : Ctx} (hc : Finishes c) (A : Judge) (b : Nat) {tl tr : Tr} (k : Nat) :
    ∀ (f n j : Nat) (h : HalfP), Half k tl tr h h →
      PathInv (fun o => ∀ p a, o = some (p, a) → FFit k tl p.1 ∧ FFit k tr p.2)
        (tryP c A b tl tr (k+1) f n j h)
  | 0, _, _, _, _ => fun _ _ h => by cases h
  | f+1, n, j, h, H => by
    rw [tryP]
    refine PathInv.bind (fill_valid (next_valid c hc tl k _) (next_valid c hc tr k _) _ _ _ H) fun o H' => ?_
    obtain ⟨ok, h'⟩ := o
    dsimp only at H' ⊢
    split
    · refine PathInv.bind (offered c A _ _ _ _ n j) fun x hx => ?_
      rcases x with (_ | ⟨p, a⟩) | ⟨n', j'⟩
      · exact fun _ _ h => by cases h
      · dsimp only
        split
        · exact fun _ _ e => by cases e
        · have := H'.q p (hx p a rfl)
          exact fun _ _ e => by cases e; exact ⟨pick H'.l this.1, pick H'.r this.2⟩
      · exact try_fit hc A b k f n' j' _ ⟨H'.l, H'.r, le_rfl, le_rfl, by simp⟩
    · exact fun _ _ e => by cases e

theorem init_shape (nd d i : Nat) (u : Nat) :
    Valid (u+3) (shape 4 nd u d i) (PSt.init (shape 4 nd u d i)) := by
  induction u generalizing d i with
  | zero =>
    simp [shape, ownerShape, PSt.init, Valid]
  | succ u ih =>
    simp only [shape, ne_eq, not_true_eq_false, false_and, if_false, PSt.init]
    exact ⟨by simp, by simp, ih _ _, ih _ _⟩

def FitsPair (k : Nat) (t : Tr) (p : VT × VT) : Prop :=
  match t with
  | .join _ _ l r => FFit k l p.1 ∧ FFit k r p.2
  | .tip _ => False

theorem full_fit {c : Ctx} (hc : Finishes c) (A : Judge) (u : Nat) :
    PathInv (fun o => ∀ p a, o = some (p,a) → FitsPair (u+2) (ftsShape u) p)
      (fullUP c A (ftsShape u) (u+3)) := by
  have v : Valid (u+3) (ftsShape u) (PSt.init (ftsShape u)) := init_shape _ _ _ _
  generalize ftsShape u = t at *
  cases t with
  | tip r => exact fun _ _ e => by cases e
  | join b n l r =>
    rw [fullUP]
    exact try_fit hc A b (u+2) _ _ _ _ ⟨v.2.2.1, v.2.2.2, le_rfl, le_rfl, by simp⟩

theorem full_fts (pos u tr lf cr : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    PathInv (fun o => ∀ p a, o = some (p,a) → FitsPair (u+2) (ftsShape u) p)
      (fullUP (upCtx (ftsCtx pos tops ds) (u+3) 0 tr lf) (accU (skipOK 0) 0 cr)
        (ftsShape u) (u+3)) :=
  full_fit (up (finishes pos tops ds) _ _ _ _) _ _

/-! Each eighth, quarter or half entry has three words for the saved opening and
one word for the high bit of the endpoint. Selection uses a separate copy. -/

def slot (i j : Nat) : Nat := 0xa40000 + 1024 * i + 32 * j

theorem slot_room {i j : Nat} (hi : i < 1024) (hj : j < 32) :
    slot i j % 8 = 0 ∧ 0xa40000 ≤ slot i j ∧ slot i j + 32 ≤ 0xb40000 ∧
    0x70000 + 32 * i + 32 ≤ 0x78000 := by unfold slot; omega

theorem slot_sep {i j k l : Nat} (hj : j < 32) (hl : l < 32) (ne : (i,j) ≠ (k,l)) :
    slot i j + 32 ≤ slot k l ∨ slot k l + 32 ≤ slot i j := by
  simp only [ne_eq, Prod.mk.injEq] at ne
  unfold slot; omega

open Survive

/-- A row for each height, shared by every node at that height. -/
def Describes (u : Nat) : Nat → Tr → Prop
  | d, .tip r => d = u+3 ∧ r = fLimit u d ∧ fMod u d = 0
  | d, .join m n l r => m = fMod u d ∧ n = fLimit u d ∧
      Describes u (d+1) l ∧ Describes u (d+1) r

theorem describes_shape {u : Nat} (hu : 4 ≤ u) (nd n d i : Nat) (hd : d+n = u) :
    Describes u d (shape 4 nd n d i) := by
  induction n generalizing d i with
  | zero =>
    rw [Nat.add_zero] at hd
    subst d
    simp (disch := omega) only [shape, ownerShape, Describes, fLimit, fMod, ite_true, if_pos, if_neg,
      Nat.add_assoc, Nat.reduceAdd, and_self]
  | succ n ih =>
    simp only [shape, ne_eq, not_true_eq_false, false_and, if_false, or_false, Describes]
    refine ⟨?_, ?_, ih _ _ (by omega), ih _ _ (by omega)⟩
    · unfold fMod
      split_ifs <;> first | rfl | omega
    · unfold fLimit
      split_ifs <;> first | rfl | omega

theorem describes_fts {u : Nat} (hu : 4 ≤ u) :
    Describes u 0 (ftsShape u) :=
  describes_shape hu _ _ _ _ (Nat.zero_add _)

def guardCalls (u : Nat) :=
  2 * 2^u * mHalfCap u * cap 0 0 + 4 * 2^u * mQuarterCap u * cap 0 1 +
    fTips u * mNonce 4 * cap 0 2

theorem guard_room {u : Nat} (hu : 4 ≤ u) (hv : u < 7) :
    2 * fTips u ≤ 1024 ∧ mHalfCap u ≤ 32 ∧ mQuarterCap u ≤ 32 ∧ mNonce 4 ≤ 32 ∧
    guardCalls u ≤ 29184 ∧ 0x60000 + 64 * fTips u ≤ 0x70000 ∧
    0xc0000 + 64 * fTips u ≤ 0xc8000 ∧ fEntry u (u+4) ≤ 0x9e0000 ∧
    fBucket u (u+4) ≤ 0xa40000 ∧ 0xb40000 + 32768 ≤ SFit.retry 0 := by
  rcases (show u = 4 ∨ u = 5 ∨ u = 6 by omega) with rfl | rfl | rfl <;>
    repeat' constructor <;> decide

/-- All internal levels at or above the owner have weight 1.
The difference for an owner subtree is exactly the three guard levels. -/
def perOwner (u : Nat) :=
  2 * mHalfCap u * cap 0 0 + 4 * mQuarterCap u * cap 0 1 + 8 * mNonce 4 * cap 0 2

theorem weighted_at (nd n d i : Nat) :
    (shape 4 nd n d i).lazyAt ftsWeight (n+3) =
      (shape 4 nd n d i).lazyAt (fun _ => 1) (n+3) + 2^n * perOwner (d+n) := by
  induction n generalizing d i with
  | zero =>
    simp only [shape, ite_true, ownerShape, Tr.lazyAt, perOwner, ftsWeight,
      Nat.add_zero, pow_zero, one_mul, mul_one]
    ring
  | succ n ih =>
    simp only [shape, ne_eq, not_true_eq_false, false_and, if_false, Tr.lazyAt,
      show n + 1 + 3 - 1 = n + 3 by omega, ih, show d+1+n = d+(n+1) by omega,
      show ftsWeight (n+1+3) = 1 by rfl, pow_succ]
    ring

theorem weighted (u : Nat) (hu : 4 ≤ u) :
    (ftsShape u).lazyHard ftsWeight (u+3) =
      (ftsShape u).lazyHard (fun _ => 1) (u+3) + guardCalls u := by
  cases u with
  | zero => omega
  | succ n =>
    simp only [ftsShape, shape, ne_eq, not_true_eq_false, false_and, if_false, Tr.lazyHard,
      show n + 1 + 3 - 1 = n + 3 by omega, weighted_at, show 0+1+n = n+1 by omega,
      perOwner, guardCalls, fTips, pow_succ]
    ring

theorem calls {u : Nat} (hu : 4 ≤ u) (hv : u < 7) :
    fCost u ≤ mTop 4 + (ftsShape u).lazyHard (fun _ => 1) (u+3) + 29184 := by
  rw [fCost, weighted u hu, ← Nat.add_assoc]
  exact Nat.add_le_add_left (guard_room hu hv).2.2.2.2.1 _

open ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.MemPreds

/-- Two low limbs in the ordinary entry and the high bit beside the
opening. The link and child indices remain in the ordinary third word. -/
structure Entry (s : MachineState) (eb i j : Nat) (e : PEnt) : Prop where
  low : s.getMem (BitVec.ofNat 64 (eb + 24*j)) = nodeLo0 e.v
  high : s.getMem (BitVec.ofNat 64 (eb + 24*j + 8)) = nodeLo1 e.v
  bit : s.getMem (BitVec.ofNat 64 (slot i j + 24)) = BitVec.ofNat 64 (nodeHiBit e.v)
  mid : NodeAt s (BitVec.ofNat 64 (slot i j)) e.mid

/-- The twin comparison ignores the two saved openings. -/
theorem twin_iff {s : MachineState} {eb i j k : Nat} {e f : PEnt}
    (a : Entry s eb i j e) (b : Entry s eb i k f) :
    (s.getMem (BitVec.ofNat 64 (eb + 24*j)) = s.getMem (BitVec.ofNat 64 (eb + 24*k)) ∧
     s.getMem (BitVec.ofNat 64 (eb + 24*j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24*k + 8)) ∧
     s.getMem (BitVec.ofNat 64 (slot i j + 24)) = s.getMem (BitVec.ofNat 64 (slot i k + 24))) ↔
      e.v = f.v := by
  rw [a.low, a.high, a.bit, b.low, b.high, b.bit]
  constructor
  · rintro ⟨h0,h1,h2⟩
    refine ShrincsGolfCandidate.S2795.node_eq_of_parts h0 h1 ?_
    have z := congrArg BitVec.toNat h2
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at z
    unfold nodeHiBit at z ⊢
    split_ifs at * <;> omega
  · intro h; rw [h]; exact ⟨rfl,rfl,rfl⟩

/-- Copying three words of the chosen guard slot gives its saved node. -/
theorem picked {s u : MachineState} {eb i j : Nat} {e : PEnt}
    (a : Entry s eb i j e)
    (copy : ∀ off ∈ [0#64, 8#64, 16#64],
      u.getMem (BitVec.ofNat 64 (0x70000 + 32*i) + off) =
      s.getMem (BitVec.ofNat 64 (slot i j) + off)) :
    NodeAt u (BitVec.ofNat 64 (0x70000 + 32*i)) e.mid := by
  have z := copy 0 (by simp)
  rw [show (0 : BitVec 64) = 0#64 by rfl, BitVec.add_zero, BitVec.add_zero] at z
  exact ⟨z.trans a.mid.1, (copy 8 (by simp)).trans a.mid.2.1, (copy 16 (by simp)).trans a.mid.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme

/-- Selection of an eighth, quarter or half entry. x6 is the zero-based
entry number, x8 the heap index, x28 the entry pointer and x10 the output.
Leave the child indices and the ordinary pick cursor in place. -/
def pickCode : List (BitVec 32) := [
  0x00a403b7#32, 0x00a41e93#32, 0x01d383b3#32, 0x00531e93#32, 0x01d383b3#32,
  0x00010eb7#32, 0x01d50eb3#32, 0x000e3603#32, 0x008e3683#32, 0x0003b283#32,
  0x0083bf03#32, 0x0103bf83#32, 0x0183b383#32, 0x005eb023#32, 0x01eeb423#32,
  0x01feb823#32, 0x00c53023#32, 0x00d53423#32, 0x00753823#32]

shrincs_block pickBlock := symRun {} pickCode 0x1000#64 19
set_option maxHeartbeats 600000 in
theorem pick_run {im : Image} {pc : Word} (hc : CodeAt im pc pickCode)
    {s : MachineState} (hp : s.pc = pc) {eb i j : Nat} {e : PEnt}
    (src : Entry s eb i j e) (hi : i < 1024) (hj : j < 32)
    (ha : eb % 8 = 0) (hz : eb + 24*j + 24 ≤ 0x9e0000)
    (idx : s.getReg .x8 = BitVec.ofNat 64 i) (num : s.getReg .x6 = BitVec.ofNat 64 j)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 (eb + 24*j))
    (dst : s.getReg .x10 = BitVec.ofNat 64 (0x60000+32*i)) :
    ∃ t, Steps im s 19 19 t ∧ t.pc = pc+76 ∧
      NodeAt t (BitVec.ofNat 64 (0x60000+32*i)) e.v ∧
      NodeAt t (BitVec.ofNat 64 (0x70000+32*i)) e.mid ∧
      RegsPreserved [.x5,.x7,.x12,.x13,.x29,.x30,.x31] s t ∧
      MemEqOutside [(0x60000+32*i,0x60000+32*i+24),(0x70000+32*i,0x70000+32*i+24)] s t := by
  have off : (s.getReg .x8 <<< (10 : Nat)) + 10747904#64 + (s.getReg .x6 <<< (5 : Nat)) =
      BitVec.ofNat 64 (slot i j) := by
    rw [idx, num, ← BitVec.twoPow_mul_eq_shiftLeft, ← BitVec.twoPow_mul_eq_shiftLeft,
      slot, BitVec.ofNat_add, BitVec.ofNat_add 0xa40000 (1024*i),
      BitVec.ofNat_mul 1024 i, BitVec.ofNat_mul 32 j, BitVec.add_comm (BitVec.ofNat 64 0xa40000)]
    rfl
  have ok (x off : Nat) (al : x%8 = 0) (ao : off%8 = 0)
      (room : x+off+8 ≤ MEMORY_BYTES) :
      accessValid (BitVec.ofNat 64 x + BitVec.ofNat 64 off) 8 = true := by
    unfold MEMORY_BYTES at room
    rw [bv_ofNat_add]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · unfold MEMORY_BYTES; omega
    · omega
  have step := symRun_reloc pickBlock (by decide) hc s hp (by
    simp only [Result.obligs,pickBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    simp only [show (10#64).toNat % 64 = 10 from rfl, show (5#64).toNat % 64 = 5 from rfl, off,dst,ptr]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply ok
      all_goals try simp only [slot,MEMORY_BYTES]
      all_goals omega)
  let t := pickBlock.res.st.toState s (pickBlock.res.pc.eval s + (pc - 4096#64))
  have mem (q : Word) : t.getMem (s.getReg .x10 + q) =
      if q = 16#64 then s.getMem (BitVec.ofNat 64 (slot i j) + 24#64)
      else if q = 8#64 then s.getMem (s.getReg .x28 + 8#64)
      else if q = 0#64 then s.getMem (s.getReg .x28)
      else if q = 65552#64 then s.getMem (BitVec.ofNat 64 (slot i j) + 16#64)
      else if q = 65544#64 then s.getMem (BitVec.ofNat 64 (slot i j) + 8#64)
      else if q = 65536#64 then s.getMem (BitVec.ofNat 64 (slot i j))
      else s.getMem (s.getReg .x10 + q) := by
    simp only [t,SymState.toState_getMem,pickBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      BitVec.add_right_inj]
    rw [show (10#64).toNat % 64 = 10 from rfl, show (5#64).toNat % 64 = 5 from rfl, off]
  refine ⟨t,step,bv_reloc_pc0 pc 76,?_,?_,SymState.regsPreserved rfl s _,?_⟩
  · rw [← dst]
    refine ⟨?_,?_,?_⟩
    · simpa [ptr,src.low] using mem 0
    · simpa [ptr,bv_ofNat_add (eb+24*j) 8,src.high] using mem 8
    · simpa [bv_ofNat_add (slot i j) 24,src.bit] using mem 16
  · apply picked src
    have d : BitVec.ofNat 64 (0x70000+32*i) = s.getReg .x10 + 65536#64 := by
      rw [dst,bv_ofNat_add (0x60000+32*i) 65536,show 0x60000+32*i+65536 = 0x70000+32*i by omega]
    intro x hx
    rw [d,BitVec.add_assoc,mem]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · intro p h
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at h1 h2
    have ne (q : Word) (hq : q.toNat < 24 ∨ 65536 ≤ q.toNat ∧ q.toNat < 65560) :
        p ≠ s.getReg .x10 + q := by
      rintro rfl
      rw [dst,BitVec.toNat_add,BitVec.toNat_ofNat] at h1 h2
      omega
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hk
    simp only [pickBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval,E.eval] <;> exact ne _ (by decide)

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard
