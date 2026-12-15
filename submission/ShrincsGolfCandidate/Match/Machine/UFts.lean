import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.UOne
import ShrincsGolfCandidate.Match.Machine.SgNatWrap

/-! # F joint search

Track the saved openings and the endpoints through arbitrary oracle paths.
The two guard levels use the chain range, including the high bit.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

def Good (k : Nat) (v m : Node) : Prop :=
  if k ≤ 1 then InChain v ∧ InChain m else InMerkle v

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
      (ftsChainSaveM pos 0 ow d idx e (chainNodeOf a)) := by
  unfold ftsChainSaveM
  refine PathInv.bind (run_range _ _ _ _ _ _ _ (chain_range a)) fun m hm => ?_
  exact PathInv.bind (run_range _ _ _ _ _ _ _ hm) fun v hv => ⟨hv, hm⟩

theorem finishes (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    Finishes (ftsCtx pos tops ds) := by
  intro k i a
  match k with
  | 0 => exact saved ..
  | 1 => exact saved ..
  | k+2 =>
    simp only [ftsCtx, Good, if_neg (by omega : ¬ k + 2 ≤ 1)]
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

/-- The state height is the number of edges above a quarter. -/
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
    cases k <;> exact a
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
    Valid (u+2) (shape 4 nd u d i) (PSt.init (shape 4 nd u d i)) := by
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
    PathInv (fun o => ∀ p a, o = some (p,a) → FitsPair (u+1) (ftsShape u) p)
      (fullUP c A (ftsShape u) (u+2)) := by
  have v : Valid (u+2) (ftsShape u) (PSt.init (ftsShape u)) := init_shape _ _ _ _
  generalize ftsShape u = t at *
  cases t with
  | tip r => exact fun _ _ e => by cases e
  | join b n l r =>
    rw [fullUP]
    exact try_fit hc A b (u+1) _ _ _ _ ⟨v.2.2.1, v.2.2.2, le_rfl, le_rfl, by simp⟩

theorem full_fts (pos u tr lf cr : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    PathInv (fun o => ∀ p a, o = some (p,a) → FitsPair (u+1) (ftsShape u) p)
      (fullUP (upCtx (ftsCtx pos tops ds) (u+2) 0 tr lf) (accU (skipOK 0) 0 cr)
        (ftsShape u) (u+2)) :=
  full_fit (up (finishes pos tops ds) _ _ _ _) _ _

/-! Each quarter or half entry has three words for the saved opening and
one word for the high bit of the endpoint. Selection uses a separate copy. -/

def slot (i j : Nat) : Nat := 0x640000 + 1024 * i + 32 * j

theorem slot_room {i j : Nat} (hi : i < 512) (hj : j < 32) :
    slot i j % 8 = 0 ∧ 0x640000 ≤ slot i j ∧ slot i j + 32 ≤ 0x730000 ∧
    0x730000 + 32 * i + 32 ≤ 0x740000 := by unfold slot; omega

theorem slot_sep {i j k l : Nat} (hj : j < 32) (hl : l < 32) (ne : (i,j) ≠ (k,l)) :
    slot i j + 32 ≤ slot k l ∨ slot k l + 32 ≤ slot i j := by
  simp only [ne_eq, Prod.mk.injEq] at ne
  unfold slot; omega

theorem guard_room : ∀ u < 7, 4 ≤ u →
    2 * tip0 u ≤ 512 ∧ mHalfCap u ≤ 32 ∧ mNonce 4 ≤ 32 ∧
    (2 * 2 ^ u * mHalfCap u * cap 0 0 + tip0 u * mNonce 4 * cap 0 1 ≤ 17280) := by
  decide +kernel

/-- This difference counts the extra guard calls even on repeated inputs. -/
theorem weighted : ∀ u < 7, 4 ≤ u →
    (ftsShape u).lazyHard ftsWeight (u+2) = (ftsShape u).lazyHard (fun _ => 1) (u+2) +
      (2 * 2 ^ u * mHalfCap u * cap 0 0 + tip0 u * mNonce 4 * cap 0 1) := by
  decide +kernel

theorem calls {u : Nat} (hu : 4 ≤ u) (hu' : u < 7) :
    fCost u ≤ mTop 4 + (ftsShape u).lazyHard (fun _ => 1) (u+2) + 17280 := by
  rw [fCost, weighted u hu' hu, ← Nat.add_assoc]
  exact Nat.add_le_add_left (guard_room u hu' hu).2.2.2 _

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
      u.getMem (BitVec.ofNat 64 (0x730000 + 32*i) + off) =
      s.getMem (BitVec.ofNat 64 (slot i j) + off)) :
    NodeAt u (BitVec.ofNat 64 (0x730000 + 32*i)) e.mid := by
  have z := copy 0 (by simp)
  rw [show (0 : BitVec 64) = 0#64 by rfl, BitVec.add_zero, BitVec.add_zero] at z
  exact ⟨z.trans a.mid.1, (copy 8 (by simp)).trans a.mid.2.1, (copy 16 (by simp)).trans a.mid.2.2⟩

/-! ### Restoring the opening selected at a quarter or a half -/

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

abbrev pickRegs := [Reg.x5, .x6, .x7]
abbrev opening (i : Nat) := 0x730000 + 32*i

private theorem scale (a n : Nat) :
    BitVec.ofNat 64 a <<< n = BitVec.ofNat 64 (a * 2^n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod]

shrincs_block pickJump := symRun {} ((CODE_SG_ms_search.drop 101).take 1) 0x150c#64 1
shrincs_block pickFlag := symRun {} ((CODE_SG_ms_f.drop 108).take 1) 0x48f0#64 1
shrincs_block pickDepth := symRun {} ((CODE_SG_ms_f.drop 109).take 2) 0x48f4#64 2
shrincs_block pickCopy := symRun { noAlias := true } ((CODE_SG_ms_f.drop 111).take 17) 0x48fc#64 17
shrincs_block pickClear := symRun {} ((CODE_SG_ms_f.drop 128).take 2) 0x4940#64 2

theorem pickStart {s : MachineState} {i tips : Nat}
    (pc : s.pc = ad SG_PC_ms_search 101) (flag : s.getReg .x23 = 127#64)
    (x8 : s.getReg .x8 = BitVec.ofNat 64 i) (x20 : s.getReg .x20 = BitVec.ofNat 64 tips)
    (hi : i < 512) (ht : tips ≤ 256) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = (if i < tips / 2 then 0x4940#64 else 0x48fc#64) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := symRun_sound pickJump (CodeAt.sub codeAt_SG_ms_search 101 1 (by decide)) s pc trivial
  let u := pickJump.res.toState s
  have b := symRun_sound pickFlag (CodeAt.sub codeAt_SG_ms_f 108 1 (by decide)) u rfl trivial
  let v := pickFlag.res.toState u
  have p : v.pc = 0x48f4#64 := by
    simp only [v,u,Result.toState_pc,Result.toState_getReg,pickFlag.res,pickJump.res,RegFile.get,
      E.eval,CmpOp.eval,flag]; rfl
  have c := symRun_sound pickDepth (CodeAt.sub codeAt_SG_ms_f 109 2 (by decide)) v p trivial
  refine ⟨_,(a.trans b).trans c,?_,?_,fun _ => rfl⟩
  · have x : v.getReg .x8 = BitVec.ofNat 64 i := x8
    have y : v.getReg .x20 = BitVec.ofNat 64 tips := x20
    simp only [Result.toState_pc,pickDepth.res,E.eval,BinOp.eval,CmpOp.eval,x,y,
      BitVec.ult,BitVec.toNat_ushiftRight,BitVec.reduceToNat,Nat.reduceMod,
      Nat.shiftRight_eq_div_pow,bv_ofNat_toNat_of_lt (show i < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show tips < 2^64 by omega),decide_eq_true_eq]
  · intro r hr
    cases r <;> first | rfl | simp at hr

theorem pickStore {s : MachineState} {eb i j h : Nat} {e : PEnt}
    (pc : s.pc = 0x48fc#64) (hi : i < 512) (hj : j < 32)
    (ha : h % 8 = 0) (hh : h + 24 ≤ 0x640000)
    (x7 : s.getReg .x7 = BitVec.ofNat 64 j) (x8 : s.getReg .x8 = BitVec.ofNat 64 i)
    (x31 : s.getReg .x31 = BitVec.ofNat 64 h) (en : Entry s eb i j e) :
    ∃ t, Stp signImage SG_PC_ms_search 17 102 pickRegs s t ∧
      t.getMem (BitVec.ofNat 64 (h+16)) = BitVec.ofNat 64 (nodeHiBit e.v) ∧
      NodeAt t (BitVec.ofNat 64 (opening i)) e.mid ∧
      MemEqOutside [(h+16,h+24),(opening i,opening i+24)] s t := by
  obtain ⟨al,lo,up,bound⟩ := slot_room hi hj
  have a : (s.getReg .x8 <<< 10) + 0x640000#64 + (s.getReg .x7 <<< 5) = BitVec.ofNat 64 (slot i j) := by
    rw [x8,x7,scale,scale,ad8,ad8]
    apply congrArg (BitVec.ofNat 64); unfold slot; omega
  have b : (s.getReg .x8 <<< 5) + 0x730000#64 = BitVec.ofNat 64 (opening i) := by
    rw [x8,scale,ad8]
    apply congrArg (BitVec.ofNat 64); unfold opening; omega
  have b8 : (s.getReg .x8 <<< 5) + 0x730008#64 = BitVec.ofNat 64 (opening i + 8) := by
    rw [x8,scale,ad8]
    apply congrArg (BitVec.ofNat 64); unfold opening; omega
  have b16 : (s.getReg .x8 <<< 5) + 0x730010#64 = BitVec.ofNat 64 (opening i + 16) := by
    rw [x8,scale,ad8]
    apply congrArg (BitVec.ofNat 64); unfold opening; omega
  have oa : opening i % 8 = 0 := by unfold opening; omega
  have ol : 0x730000 ≤ opening i := by unfold opening; omega
  change opening i + 32 ≤ 0x740000 at bound
  have st := symRun_sound pickCopy (CodeAt.sub codeAt_SG_ms_f 111 17 (by decide)) s pc (by
    simp only [Result.obligs,pickCopy.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,a,b,b8,b16,x31,BitVec.add_zero,ad8]
    repeat' apply And.intro
    all_goals first | exact ok (by omega) (by unfold MEMORY_BYTES; omega)
                    | exact ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega))
  let t := pickCopy.res.toState s
  have mem : ∀ x, t.getMem x =
      if x = BitVec.ofNat 64 (opening i+16) then s.getMem (BitVec.ofNat 64 (slot i j+16))
      else if x = BitVec.ofNat 64 (opening i+8) then s.getMem (BitVec.ofNat 64 (slot i j+8))
      else if x = BitVec.ofNat 64 (opening i) then s.getMem (BitVec.ofNat 64 (slot i j))
      else if x = BitVec.ofNat 64 (h+16) then s.getMem (BitVec.ofNat 64 (slot i j+24))
      else s.getMem x := by
    intro x
    simp only [t,Result.toState_getMem,pickCopy.res,memEval,Addr.eval,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,a,b,b8,b16,x31,ad8]
  refine ⟨t,⟨st,rfl,SymState.regsPreserved rfl s _⟩,?_,picked en ?_,?_⟩
  · rw [mem,if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)),
      if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)),
      if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)),if_pos rfl,en.bit]
  · intro off ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    change t.getMem (BitVec.ofNat 64 (opening i) + off) = _
    have n : BitVec.ofNat 64 (opening i) ≠ BitVec.ofNat 64 (opening i+16) :=
      ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    have m : BitVec.ofNat 64 (opening i+8) ≠ BitVec.ofNat 64 (opening i+16) :=
      ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    have l : BitVec.ofNat 64 (opening i) ≠ BitVec.ofNat 64 (opening i+8) :=
      ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    rcases ho with rfl | rfl | rfl <;> rw [mem] <;> simp only [BitVec.add_zero,ad8,n,m,l,if_false,if_true]
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hx
    rw [mem]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | (subst x; rw [tn (by unfold MEMORY_BYTES; omega)] at hx; omega)

/-- The selected entry index is still in x7 at the jump from word 101.
Only the two guard levels use the opening buffer. -/
theorem pickRun {s : MachineState} {eb i j h tips : Nat} {e : PEnt}
    (pc : s.pc = ad SG_PC_ms_search 101) (flag : s.getReg .x23 = 127#64)
    (hi : i < 512) (ht : tips ≤ 256)
    (ha : h % 8 = 0) (hh : h + 24 ≤ 0x640000)
    (x7 : s.getReg .x7 = BitVec.ofNat 64 j) (x8 : s.getReg .x8 = BitVec.ofNat 64 i)
    (x20 : s.getReg .x20 = BitVec.ofNat 64 tips) (x31 : s.getReg .x31 = BitVec.ofNat 64 h)
    (en : tips / 2 ≤ i → j < 32 ∧ Entry s eb i j e) :
    ∃ t, Stp signImage SG_PC_ms_search (if i < tips / 2 then 6 else 21) 102 pickRegs s t ∧
      t.getMem (BitVec.ofNat 64 (h+16)) =
        (if i < tips / 2 then 0#64 else BitVec.ofNat 64 (nodeHiBit e.v)) ∧
      (tips / 2 ≤ i → NodeAt t (BitVec.ofNat 64 (opening i)) e.mid) ∧
      MemEqOutside [(h+16,h+24),(opening i,opening i+24)] s t := by
  obtain ⟨u,su,pu,ru,mu⟩ := pickStart pc flag x8 x20 hi ht
  have u31 := (ru _ (by decide)).trans x31
  split_ifs at pu ⊢ with low
  · have st := symRun_sound pickClear (CodeAt.sub codeAt_SG_ms_f 128 2 (by decide)) u pu (by
      simp only [Result.obligs,pickClear.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u31,ad8]
      exact ok (by omega) (by unfold MEMORY_BYTES; omega))
    have mem : ∀ a, (pickClear.res.toState u).getMem a =
        if a = BitVec.ofNat 64 (h+16) then 0#64 else s.getMem a := by
      intro a
      simp only [Result.toState_getMem,pickClear.res,memEval,Addr.eval,E.eval,u31,ad8,mu]
    refine ⟨_,⟨su.trans st,rfl,ru.trans (c₂ := []) (SymState.regsPreserved (st := pickClear.res.st) rfl u _)
        (by decide) (by decide)⟩,by rw [mem,if_pos rfl],fun hi => by omega,?_⟩
    intro a hx
    have := hx (h+16,h+24) (by simp)
    rw [mem,if_neg]
    intro eq
    rw [eq,tn (by unfold MEMORY_BYTES; omega)] at this
    omega
  · obtain ⟨hj,entry⟩ := en (by omega)
    have eu : Entry u eb i j e :=
      ⟨(mu _).trans entry.low,(mu _).trans entry.high,(mu _).trans entry.bit,
       (mu _).trans entry.mid.1,(mu _).trans entry.mid.2.1,(mu _).trans entry.mid.2.2⟩
    obtain ⟨t,run,bit,nd,frame⟩ := pickStore pu hi hj ha hh
      ((ru _ (by decide)).trans x7) ((ru _ (by decide)).trans x8) u31 eu
    exact ⟨t,⟨su.trans run.run,run.pc,ru.trans run.regs (by decide) (fun _ h => h)⟩,
      bit,fun _ => nd,fun x hx => (frame x hx).trans (mu x)⟩


/-! ### The two guard chains

At word 79 the reduced node is in x10–12. The opening is written
exactly when the remaining step count equals the digit, including the
first and last iteration. The last word of the slot is reserved for
the endpoint bit. -/

open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_HBUF ADDR_HOUT)
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

section ChainRun

abbrev W := BitVec.ofNat 64
abbrev gRegs := [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]
abbrev gBuf := (0x1000,0x1060)
abbrev gArea (p : Nat) := [gBuf,(p,p+32)]

structure Frame (p : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved gRegs s t
  mem : MemEqOutside (gArea p) s t

structure Param where
  pos : Nat
  ow : Nat
  d : Nat
  idx : Nat
  e : Nat
  p : Nat
  small : e < 128
  al : p % 8 = 0
  lo : 0x640000 ≤ p
  hi : p+32 ≤ 0x730000

abbrev hdr (g : Param) (st : Nat) := packHdr0 0 KIND_BGS_GUARD 0 g.idx g.d st 0

structure Args (g : Param) (st n : Nat) (s : MachineState) : Prop where
  h14 : s.getReg .x14 = hdr g st
  h15 : s.getReg .x15 = W g.p
  h16 : s.getReg .x16 = W n
  h17 : s.getReg .x17 = W g.e
  word : s.getMem 0x1008#64 = W (bgsWord1 g.pos 0 g.ow)
  p4 : s.getMem 0x1020#64 = 0#64
  p5 : s.getMem 0x1028#64 = 0#64
  p6 : s.getMem 0x1030#64 = 0#64
  p7 : s.getMem 0x1038#64 = 0#64

structure Live (g : Param) (st n : Nat) (s : MachineState) (x : Node) : Prop extends Args g st n s where
  pc : s.pc = 0x487c#64
  low : s.getReg .x10 = nodeLo0 x
  high : s.getReg .x11 = nodeLo1 x
  bit : s.getReg .x12 = W (nodeHiBit x)
  mid : n = g.e → NodeAt s (W g.p) x

structure Answer (s : MachineState) (a : BitVec 256) : Prop where
  w0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64
  w1 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64
  w2 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64

abbrev fcut (i n : Nat) := (CODE_SG_ms_f.drop i).take n
shrincs_block reduceC := symRun {} (fcut 73 2) 0x4864#64 2
shrincs_block testC := symRun {} (fcut 75 1) 0x486c#64 1
shrincs_block saveC := symRun {} (fcut 76 3) 0x4870#64 3
shrincs_block doneC := symRun {} (fcut 79 1) 0x487c#64 1
shrincs_block inputC := symRun {} (fcut 80 10) 0x4880#64 10
shrincs_block backC := symRun {} (fcut 91 5) 0x48ac#64 5
shrincs_block exitC := symRun { noAlias := true } (fcut 96 4) 0x48c0#64 4

variable {g : Param} {st n p : Nat} {s t u : MachineState} {x : Node} {a : BitVec 256}

theorem Frame.trans (h : Frame p s t) (k : Frame p t u) : Frame p s u :=
  ⟨h.regs.trans k.regs (fun _ z => z) (fun _ z => z),h.mem.trans k.mem⟩

theorem Frame.ofBuf (r : RegsPreserved gRegs s t) (m : MemEqOutside [gBuf] s t) : Frame p s t :=
  ⟨r,fun x hx => m x fun b hb => hx b (by simp only [List.mem_singleton] at hb; simp [hb,gArea])⟩

theorem Args.keep (a : Args g st n s) (r : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13] s t)
    (m : ∀ i : Word, i.toNat < 0x640000 → t.getMem i = s.getMem i) : Args g st n t :=
  ⟨(r _ (by decide)).trans a.h14,(r _ (by decide)).trans a.h15,(r _ (by decide)).trans a.h16,
   (r _ (by decide)).trans a.h17,(m _ (by decide)).trans a.word,(m _ (by decide)).trans a.p4,
   (m _ (by decide)).trans a.p5,(m _ (by decide)).trans a.p6,(m _ (by decide)).trans a.p7⟩

theorem storeC (pc : s.pc = 0x4870#64) (ptr : s.getReg .x15 = W g.p)
    (l : s.getReg .x10 = nodeLo0 x) (h : s.getReg .x11 = nodeLo1 x) (b : s.getReg .x12 = W (nodeHiBit x)) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = 0x487c#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(g.p,g.p+32)] s t ∧ NodeAt t (W g.p) x := by
  have al := g.al
  have hi := g.hi
  have run := symRun_sound saveC (CodeAt.sub codeAt_SG_ms_f 76 3 (by decide)) s pc (by
    simp only [Result.obligs,saveC.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,W,ad8,BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact ok (by omega) (by unfold MEMORY_BYTES; omega))
  let t := saveC.res.toState s
  have mem : ∀ j, t.getMem j =
      if j = W (g.p+16) then W (nodeHiBit x) else if j = W (g.p+8) then nodeLo1 x
      else if j = W g.p then nodeLo0 x else s.getMem j := by
    intro j
    simp only [t,Result.toState_getMem,saveC.res,memEval,Addr.eval,E.eval,ptr,W,ad8,BitVec.add_zero,l,h,b]
  refine ⟨t,run,rfl,by intro i; cases i <;> rfl,?_,?_⟩
  · intro j hj
    have := hj _ (List.mem_singleton_self _)
    rw [mem]
    split_ifs <;> first | rfl | (subst j; rw [tn (by unfold MEMORY_BYTES; omega)] at this; omega)
  · unfold NodeAt
    rw [mem,mem,mem,show W g.p + 8#64 = W (g.p+8) from ad8 _ 8,show W g.p + 16#64 = W (g.p+16) from ad8 _ 16]
    simp only [W,if_true]
    repeat' apply And.intro
    all_goals repeat' rw [if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega))]
    all_goals trivial

theorem reduceRun (pc : s.pc = 0x4864#64) (args : Args g st n s) (hn : n < 128) (out : Answer s a) :
    ∃ t k, k ≤ 21 ∧ Steps signImage s (k-3) k t ∧ Live g st n t (chainNodeOf a) ∧ Frame g.p s t ∧
      (n ≠ g.e → ∀ i, t.getMem i = s.getMem i) := by
  have pre := symRun_sound reduceC (CodeAt.sub codeAt_SG_ms_f 73 2 (by decide)) s pc trivial
  let v := reduceC.res.toState s
  obtain ⟨w,run,pw,l,h,b,r,m⟩ := houtNodeChain_spec codeAt_SG_hout_node_c1 v rfl a rfl out.w0 out.w1 out.w2
  have p : w.pc = 0x486c#64 := by rw [pw]; change 0x486c#64 &&& ~~~1#64 = _; decide
  have test := symRun_sound testC (CodeAt.sub codeAt_SG_ms_f 75 1 (by decide)) w p trivial
  let u := testC.res.toState w
  have ru : RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13] s u := by
    intro i hi
    have e := r i (fun z => hi ((by decide : ∀ i ∈ houtNodeC1Clob, i ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13]) i z))
    cases i <;> first | exact e | simp at hi
  have mu : ∀ i, u.getMem i = s.getMem i := m
  have au := args.keep ru (fun i _ => mu i)
  have pu : u.pc = if n = g.e then 0x4870#64 else 0x487c#64 := by
    have e : (w.getReg .x16 = w.getReg .x17) ↔ n = g.e := by
      change (u.getReg .x16 = u.getReg .x17) ↔ _
      rw [au.h16,au.h17]
      exact ⟨fun z => by
        have h := congrArg BitVec.toNat z
        rw [tn (by unfold MEMORY_BYTES; omega),tn (by have := g.small; unfold MEMORY_BYTES; omega)] at h
        exact h,fun z => by rw [z]⟩
    simp [u,testC.res,E.eval,CmpOp.eval,e]
  have z := (pre.trans run).trans test
  by_cases eq : n = g.e
  · obtain ⟨t,run',pt,rt,mt,mid⟩ := storeC (g := g) (x := chainNodeOf a) (pu.trans (if_pos eq)) au.h15 l h b
    have at' := au.keep (t := t) (fun i _ => rt i) (fun i hi => mt i (by
      intro q hq; rw [List.mem_singleton.mp hq]; exact Or.inl (hi.trans_le g.lo)))
    refine ⟨t,21,le_rfl,z.trans run',⟨at',pt,(rt _).trans l,(rt _).trans h,(rt _).trans b,fun _ => mid⟩,
      ⟨fun i hi => (rt i).trans (ru.mono (by decide : ∀ j ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13], j ∈ gRegs) i hi),?_⟩,
      fun ne => absurd eq ne⟩
    intro i hi
    exact (mt i fun q hq => hi q (List.mem_cons_of_mem _ hq)).trans (mu i)
  · exact ⟨u,18,by decide,z,⟨au,pu.trans (if_neg eq),l,h,b,fun e => absurd e eq⟩,
      ⟨ru.mono (by decide),fun i _ => mu i⟩,fun _ => mu⟩


theorem guardQuery (live : Live g st (n+1) s x) (tv : t.getReg .x10 = ADDR_HBUF) (tl : t.getReg .x11 = 64#64)
  (mem : ∀ i, t.getMem i =
      if i = 0x1018#64 then nodeLo1 x else if i = 0x1010#64 then nodeLo0 x
      else if i = 0x1000#64 then (W (nodeHiBit x) <<< 40) ||| hdr g st else s.getMem i) :
    hashInput t = wireBgsGuard g.pos 0 g.ow g.d g.idx st x := by
  · unfold wireBgsGuard wireCircuit
    apply hashInput_eq_mkQuery t ADDR_HBUF 1 le_rfl _ tv tl (by decide) (by decide)
    intro i hi
    refine (mem _).trans ?_
    interval_cases i <;> simp [ADDR_HBUF,nodesPayloadWord,hiMaskOf_singleton]
    · rw [BitVec.or_comm]
      exact packHdr0_or_hiMask _ _ _ _ _ _ (lt_trans (nodeHiBit_lt2 x) (by decide))
    · exact live.word
    · exact live.p4
    · exact live.p5
    · exact live.p6
    · exact live.p7

theorem stepInput (live : Live g st (n+1) s x) (hn : n+1 < 128) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = 0x48a8#64 ∧ t.getReg .x5 = 0#64 ∧
      hashArgumentsValid t = true ∧ hashInput t = wireBgsGuard g.pos 0 g.ow g.d g.idx st x ∧
      t.getReg .x12 = ADDR_HOUT ∧ Args g st (n+1) t ∧
      RegsPreserved gRegs s t ∧ MemEqOutside [gBuf] s t := by
  have branch := symRun_sound doneC (CodeAt.sub codeAt_SG_ms_f 79 1 (by decide)) s live.pc trivial
  let v := doneC.res.toState s
  have nz : s.getReg .x16 ≠ 0#64 := by
    rw [live.h16]
    exact ne' (by unfold MEMORY_BYTES; omega) (by decide) (by omega)
  have pv : v.pc = 0x4880#64 := by simp [v,doneC.res,E.eval,CmpOp.eval,nz]
  have pre := symRun_sound inputC (CodeAt.sub codeAt_SG_ms_f 80 10 (by decide)) v pv (by
    simp [Result.obligs,inputC.res,Oblig.all])
  let t := inputC.res.toState v
  have tv : t.getReg .x10 = ADDR_HBUF := rfl
  have tl : t.getReg .x11 = 64#64 := rfl
  have mem : ∀ i, t.getMem i =
      if i = 0x1018#64 then nodeLo1 x else if i = 0x1010#64 then nodeLo0 x
      else if i = 0x1000#64 then (W (nodeHiBit x) <<< 40) ||| hdr g st else s.getMem i := by
    intro i
    simp only [t,v,Result.toState_getMem,Result.toState_getReg,inputC.res,doneC.res,RegFile.get,
      memEval,Addr.eval,E.eval,BinOp.eval,BitVec.reduceToNat,Nat.reduceMod,live.low,live.high,live.bit,live.h14]
  refine ⟨t,branch.trans pre,rfl,rfl,hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 tv tl rfl le_rfl
    (by decide) (by decide) (by decide) (by decide),guardQuery live tv tl mem,rfl,?_,?_,?_⟩
  · exact ⟨live.h14,live.h15,live.h16,live.h17,by rw [mem]; exact live.word,
      by rw [mem]; exact live.p4,by rw [mem]; exact live.p5,by rw [mem]; exact live.p6,by rw [mem]; exact live.p7⟩
  · intro r hr
    cases r <;> first | rfl | simp [gRegs] at hr
  · intro i hi
    have := hi gBuf (by simp)
    rw [mem]
    split_ifs <;> first | rfl | (subst i; exfalso; revert this; decide)


theorem advance (pc : t.pc = 0x48a8#64) (dest : t.getReg .x12 = ADDR_HOUT)
    (args : Args g st (n+1) t) (h : st+1 < 128) (a : BitVec 256) :
    ∃ v, Steps signImage (writeHash t a) 5 5 v ∧ v.pc = 0x4864#64 ∧
      Args g (st+1) n v ∧ Answer v a ∧ RegsPreserved gRegs t v ∧ MemEqOutside [gBuf] t v := by
  have p : (writeHash t a).pc = 0x48ac#64 := by rw [writeHash_pc,pc]; rfl
  have run := symRun_sound backC (CodeAt.sub codeAt_SG_ms_f 91 5 (by decide)) _ p trivial
  let v := backC.res.toState (writeHash t a)
  have k : ∀ i : Word, i.toNat < 0x1040 ∨ 0x1060 ≤ i.toNat → v.getMem i = t.getMem i := by
    intro i hi
    change (writeHash t a).getMem i = _
    apply writeHash_getMem_ne
    all_goals rw [dest]; intro eq; have := congrArg BitVec.toNat eq; simp [ADDR_HOUT] at this; omega
  have out := writeHash_getMem_words t a
  rw [dest] at out
  refine ⟨v,run,rfl,⟨?_,?_,?_,?_,(k _ (by decide)).trans args.word,(k _ (by decide)).trans args.p4,
    (k _ (by decide)).trans args.p5,(k _ (by decide)).trans args.p6,(k _ (by decide)).trans args.p7⟩,
    ⟨out.1,out.2.1,out.2.2.1⟩,?_,?_⟩
  · simp only [v,Result.toState_getReg,backC.res,RegFile.get,E.eval,BinOp.eval,writeHash_getReg,args.h14]
    exact packHdr0_add_step _ _ _ _ _ h
  · exact (writeHash_getReg t a _).trans args.h15
  · simp only [v,Result.toState_getReg,backC.res,RegFile.get,E.eval,BinOp.eval,writeHash_getReg,args.h16]
    exact dec1 n
  · exact (writeHash_getReg t a _).trans args.h17
  · intro r hr
    exact (SymState.regsPreserved (st := backC.res.st) (clob := gRegs) rfl (writeHash t a) _ r hr).trans (writeHash_getReg t a r)
  · intro i hi
    have := hi gBuf (by simp)
    exact k i (by unfold gBuf at this; dsimp only at this; omega)

theorem oneGuard (live : Live g st (n+1) s x) (h : st+n+1 < 128) :
    Amt signImage s (hQuery (wireBgsGuard g.pos 0 g.ow g.d g.idx st x)) 37 fun t a _ m =>
      m = 1 ∧ Live g (st+1) n t (chainNodeOf a) ∧ Frame g.p s t ∧
        (n ≠ g.e → MemEqOutside [gBuf] s t) := by
  obtain ⟨t,z,p,h5,hv,hq,d,args,rt,mt⟩ := stepInput live (by omega)
  have hf : fetch signImage t = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_SG_ms_f 90 0x00000073#32 rfl t p).trans decode_ecall
  refine Amt.hashS z hf h5 hv hq rfl fun a => ?_
  obtain ⟨v,y,p',args',hv',rv,mv⟩ := advance p d args (by omega) a
  obtain ⟨u,k,hk,y',live',fr,mu⟩ := reduceRun p' args' (by omega) hv'
  have r := rt.trans rv (fun _ z => z) (fun _ z => z) (c := gRegs)
  have m := mt.trans mv
  exact ⟨u,_,_,37,y.trans y',by omega,by omega,le_rfl,rfl,live',
    (Frame.ofBuf r m).trans fr,fun ne i hi => (mu ne i).trans (m i hi)⟩


/-- A segment ending with n steps left. Once the segment starts at or
below the digit, no further transition writes the saved opening. -/
theorem segment (len : Nat) (live : Live g st (len+n) s x) (h : st+len+n < 128) :
    Amt signImage s (ftsChainM g.pos 0 g.ow g.d g.idx st len x) (37*len)
      fun t y _ m => m = len ∧ Live g (st+len) n t y ∧ Frame g.p s t ∧
        (len+n ≤ g.e → MemEqOutside [gBuf] s t) := by
  induction len generalizing st s x with
  | zero =>
    rw [ftsChainM]
    rw [Nat.zero_add] at live
    exact Amt.pure ⟨rfl,live,⟨fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩
  | succ len ih =>
    rw [ftsChainM]
    rw [show len+1+n = len+n+1 by omega] at live
    refine Amt.bind (oneGuard live (by omega)) (by omega) ?_
    rintro u a k m hk ⟨rfl,L,F,M⟩
    refine (ih (st := st+1) L (by omega)).mono (by omega) ?_
    rintro t y j b _ ⟨Lb,L',F',M'⟩
    rw [show st+len.succ = st+1+len by omega]
    exact ⟨by omega,L',F.trans F',fun le => (M (by omega)).trans (M' (by omega))⟩

theorem keepMid (m : MemEqOutside [gBuf] s t) (mid : NodeAt s (W g.p) x) :
    NodeAt t (W g.p) x := by
  have keep : ∀ i ≤ 16, t.getMem (W g.p + W i) = s.getMem (W g.p + W i) := by
    intro i hi
    apply m
    intro r hr
    rw [List.mem_singleton.mp hr,ad8,tn (by have := g.hi; unfold MEMORY_BYTES; omega)]
    exact Or.inr (by have := g.lo; unfold gBuf; dsimp; omega)
  have z := keep 0 (by decide)
  rw [show W 0 = 0#64 by rfl,BitVec.add_zero] at z
  exact ⟨z.trans mid.1,(keep 8 (by decide)).trans mid.2.1,(keep 16 (by decide)).trans mid.2.2⟩

theorem both (live : Live g 0 (cap 0 g.d) s x) (e : g.e ≤ cap 0 g.d) (h : cap 0 g.d < 128) :
    Amt signImage s (ftsChainSaveM g.pos 0 g.ow g.d g.idx g.e x) (37*cap 0 g.d)
      fun t y _ m => m = cap 0 g.d ∧ Live g (cap 0 g.d) 0 t y.1 ∧ Frame g.p s t ∧ NodeAt t (W g.p) y.2 := by
  unfold ftsChainSaveM
  have first := segment (n := g.e) (cap 0 g.d - g.e) (st := 0) (s := s) (x := x)
    (by rw [Nat.sub_add_cancel e]; exact live) (by omega)
  refine Amt.bind first (by omega) ?_
  rintro u mid k m hk ⟨rfl,L,F,_⟩
  rw [Nat.zero_add] at L
  refine Amt.bind (segment (n := 0) g.e L (by omega)) (by omega) ?_
  rintro t y j b _ ⟨rfl,L',F',M'⟩
  rw [show (cap 0 g.d - g.e) + g.e = cap 0 g.d by omega] at L'
  exact Amt.pure ⟨by omega,L',F.trans F',keepMid (g := g) (M' le_rfl) (L.mid rfl)⟩


structure Returned (g : Param) (ra : Word) (t : MachineState) (x y : Node) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  link : t.getReg .x1 = ra
  low : t.getReg .x10 = nodeLo0 x
  high : t.getReg .x11 = nodeLo1 x
  zero : t.getReg .x12 = 0#64
  bit : t.getMem (W (g.p+24)) = W (nodeHiBit x)
  mid : NodeAt t (W g.p) y

variable {T : Tab} {ra : Word}

theorem leave (ht : TabOK T) (live : Live g st 0 s x) {mid : Node} (hm : NodeAt s (W g.p) mid)
    (sp : s.getReg .x2 = W T.F) (save : s.getMem (W (T.F+120)) = ra) :
    ∃ t, Steps signImage s 5 5 t ∧ Returned g ra t x mid ∧ Frame g.p s t := by
  have branch := symRun_sound doneC (CodeAt.sub codeAt_SG_ms_f 79 1 (by decide)) s live.pc trivial
  let v := doneC.res.toState s
  have pv : v.pc = 0x48c0#64 := by simp [v,doneC.res,E.eval,CmpOp.eval,live.h16,W]
  obtain ⟨al,lo,hi⟩ := ht.F
  have pa := g.al
  have ph := g.hi
  have ll : 0x730000 ≤ srTabHi := by decide
  have v2 : v.getReg .x2 = W T.F := sp
  have vp : v.getReg .x15 = W g.p := live.h15
  have run := symRun_sound exitC (CodeAt.sub codeAt_SG_ms_f 96 4 (by decide)) v pv (by
    simp only [Result.obligs,exitC.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,v2,vp,W,ad8]
    repeat' apply And.intro
    all_goals first | exact ok (by omega) (by unfold MEMORY_BYTES at *; omega)
                    | exact ne' (by unfold MEMORY_BYTES at *; omega) (by unfold MEMORY_BYTES at *; omega) (by omega))
  let t := exitC.res.toState v
  have mem : ∀ i, t.getMem i = if i = W (g.p+24) then W (nodeHiBit x) else s.getMem i := by
    intro i
    have vx : v.getReg .x12 = W (nodeHiBit x) := live.bit
    simp only [t,Result.toState_getMem,exitC.res,memEval,Addr.eval,E.eval,vp,W,ad8,vx]
    rfl
  have link : t.getReg .x1 = ra := by
    simp only [t,Result.toState_getReg,exitC.res,RegFile.get,E.eval,BinOp.eval,v2,W,ad8]
    exact save
  refine ⟨t,branch.trans run,⟨?_,link,live.low,live.high,rfl,by rw [mem,if_pos rfl],?_⟩,?_,?_⟩
  · rw [← link]; rfl
  · unfold NodeAt at hm ⊢
    rw [mem,mem,mem,show W g.p + 8#64 = W (g.p+8) from ad8 _ 8,show W g.p + 16#64 = W (g.p+16) from ad8 _ 16]
    repeat' rw [if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega))]
    rw [show W g.p + 8#64 = W (g.p+8) from ad8 _ 8,show W g.p + 16#64 = W (g.p+16) from ad8 _ 16] at hm
    exact hm
  · intro r hr
    cases r <;> first | rfl | simp [gRegs] at hr
  · intro i hi
    have := hi (g.p,g.p+32) (by simp [gArea])
    rw [mem,if_neg]
    intro eq
    rw [eq,tn (by unfold MEMORY_BYTES; omega)] at this
    omega


theorem Frame.save (ht : TabOK T) (h : Frame g.p s t) (sav : s.getMem (W (T.F+120)) = ra) :
    t.getMem (W (T.F+120)) = ra := by
  obtain ⟨_,lo,hi⟩ := ht.F
  have ph := g.hi
  have ll : 0x730000 ≤ srTabHi := by decide
  refine (h.mem _ ?_).trans sav
  intro r hr
  rw [tn (by omega)]
  simp only [gArea,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> right <;> dsimp only [gBuf] <;> omega

theorem guardRun (ht : TabOK T) (pc : s.pc = 0x4864#64) (args : Args g 0 (cap 0 g.d) s)
    (out : Answer s a) (sp : s.getReg .x2 = W T.F) (save : s.getMem (W (T.F+120)) = ra)
    (e : g.e ≤ cap 0 g.d) (h : cap 0 g.d < 128) :
    Amt signImage s (ftsChainSaveM g.pos 0 g.ow g.d g.idx g.e (chainNodeOf a)) (26+37*cap 0 g.d)
      fun t y _ m => m = cap 0 g.d ∧ Returned g ra t y.1 y.2 ∧ Frame g.p s t := by
  obtain ⟨u,k,hk,z,L,F,_⟩ := reduceRun pc args h out
  refine (Amt.steps (k1 := 21) (K := 37*cap 0 g.d + 5) z (by omega) hk ?_).mono (by omega) (fun _ _ _ _ _ h => h)
  rw [← bind_pure (ftsChainSaveM ..)]
  refine Amt.bind (both L e h) (by omega) ?_
  rintro v y j m hj ⟨rfl,L',F',hm⟩
  have f := F.trans F'
  obtain ⟨t,z',ret,last⟩ := leave ht L' hm ((f.regs _ (by decide)).trans sp) (f.save ht save)
  exact (Amt.steps (k1 := 5) (K := 0) z' le_rfl le_rfl (Amt.pure ⟨rfl,ret,f.trans last⟩)).mono
    (by omega) (fun _ _ _ _ _ h => h)

end ChainRun


section GuardMerge

variable {g : Param} {i j : Nat} {s t : MachineState} {a : BitVec 256} {T : Tab} {ra : Word}

abbrev width (d : Nat) := if d = 0 then 2 else 4
abbrev retPC (d : Nat) := if d = 0 then 0x482c#64 else 0x4794#64

structure Location (g : Param) (i j : Nat) : Prop where
  depth : g.d < 2
  digit : g.e ≤ cap 0 g.d
  index : g.idx = i % width g.d
  ptr : g.p = slot i j

structure Ready (g : Param) (i j : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x4840#64
  h8 : s.getReg .x8 = W i
  h14 : s.getReg .x14 + 768#64 = hdr g 0
  h16 : s.getReg .x16 = W (cap 0 g.d)
  h17 : s.getReg .x17 = W g.e
  h25 : s.getReg .x25 = W j

structure Raw (g : Param) (s : MachineState) (a : BitVec 256) : Prop extends Answer s a where
  word : s.getMem 0x1008#64 = W (bgsWord1 g.pos 0 g.ow)
  p6 : s.getMem 0x1030#64 = 0#64
  p7 : s.getMem 0x1038#64 = 0#64

shrincs_block quarterC := symRun {} (fcut 21 8) 0x4794#64 8
shrincs_block halfC := symRun {} (fcut 59 5) 0x482c#64 5
shrincs_block setupC := symRun {} (fcut 64 9) 0x4840#64 9

theorem and3 (i : Nat) : W i &&& 3#64 = W (i%4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,show (3#64).toNat = 2^2-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

theorem and1 (i : Nat) : W i &&& 1#64 = W (i%2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ofNat,show (1#64).toNat = 1 from rfl,
    Nat.and_one_is_mod,BitVec.toNat_ofNat]
  omega

theorem headRun (loc : Location g i j) (pc : s.pc = retPC g.d)
    (x8 : s.getReg .x8 = W i) (x25 : s.getReg .x25 = W j)
    (digit : s.getMem (ShrincsGolfCandidate.S2769.Machine.ubA (152+8*g.d)) = W g.e) :
    ∃ t k, k ≤ 8 ∧ Steps signImage s k k t ∧ Ready g i j t ∧
      RegsPreserved gRegs s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have dep := loc.depth
  have idx := loc.index
  rcases (show g.d = 0 ∨ g.d = 1 by omega) with d | d
  · rw [d] at pc idx digit
    have run := symRun_sound halfC (CodeAt.sub codeAt_SG_ms_f 59 5 (by decide)) s pc (by
      simp [Result.obligs,halfC.res,Oblig.all])
    refine ⟨_,5,by decide,run,⟨rfl,x8,?_,by rw [d]; rfl,digit,x25⟩,
      SymState.regsPreserved rfl _ _,fun _ => rfl⟩
    simp only [Result.toState_getReg,halfC.res,RegFile.get,E.eval,BinOp.eval,x8,and1,hdr,idx,d]
    change (W (i%2) <<< 16) + 768#64 = packHdr0 0 KIND_BGS_GUARD 0 (i%2) 0 0 0
    generalize h : i%2 = r
    have : r < 2 := by omega
    interval_cases r <;> decide
  · rw [d] at pc idx digit
    have run := symRun_sound quarterC (CodeAt.sub codeAt_SG_ms_f 21 8 (by decide)) s pc (by
      simp [Result.obligs,quarterC.res,Oblig.all])
    refine ⟨_,8,le_rfl,run,⟨rfl,x8,?_,by rw [d]; rfl,digit,x25⟩,
      SymState.regsPreserved rfl _ _,fun _ => rfl⟩
    simp only [Result.toState_getReg,quarterC.res,RegFile.get,E.eval,BinOp.eval,x8,and3,hdr,idx,d]
    change ((W (i%4) <<< 16) ||| 0x10000000#64) + 768#64 = packHdr0 0 KIND_BGS_GUARD 0 (i%4) 1 0 0
    generalize h : i%4 = r
    have : r < 4 := by omega
    interval_cases r <;> decide

theorem setupRun (loc : Location g i j) (r : Ready g i j s) (raw : Raw g s a) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = 0x4864#64 ∧ Args g 0 (cap 0 g.d) t ∧
      Answer t a ∧ Frame g.p s t := by
  have run := symRun_sound setupC (CodeAt.sub codeAt_SG_ms_f 64 9 (by decide)) s r.pc (by
    simp [Result.obligs,setupC.res,Oblig.all])
  let t := setupC.res.toState s
  have mem : ∀ i, t.getMem i = if i = 0x1028#64 then 0#64 else if i = 0x1020#64 then 0#64 else s.getMem i := by
    intro i
    simp only [t,Result.toState_getMem,setupC.res,memEval,Addr.eval,E.eval]
    rfl
  refine ⟨t,run,rfl,⟨r.h14,?_,r.h16,r.h17,by rw [mem]; exact raw.word,by rw [mem]; rfl,
    by rw [mem]; rfl,by rw [mem]; exact raw.p6,by rw [mem]; exact raw.p7⟩,
    ⟨by rw [mem]; exact raw.w0,by rw [mem]; exact raw.w1,by rw [mem]; exact raw.w2⟩,
    SymState.regsPreserved rfl _ _,?_⟩
  · simp only [t,Result.toState_getReg,setupC.res,RegFile.get,E.eval,BinOp.eval,r.h8,r.h25,
      BitVec.reduceToNat,Nat.reduceMod,loc.ptr]
    rw [scale,scale,ad8,ad8]
    apply congrArg (BitVec.ofNat 64); unfold slot; omega
  · intro i hi
    have := hi gBuf (by simp [gArea])
    rw [mem]
    split_ifs <;> first | rfl | (subst i; exfalso; revert this; decide)


abbrev digitPtr (d : Nat) := ShrincsGolfCandidate.S2769.Machine.ubA (152+8*d)

structure Merge (g : Param) (i j nonce : Nat) (s : MachineState) (x y : Node) : Prop where
  pc : s.pc = SG_PC_hash_merge_m
  link : s.getReg .x1 = retPC g.d
  x8 : s.getReg .x8 = W i
  x10 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE 0 g.idx (g.d+1) nonce 0
  x11 : s.getReg .x11 = W (bgsWord1 g.pos 0 g.ow)
  x12 : s.getReg .x12 = nodeLo0 x
  x13 : s.getReg .x13 = nodeLo1 x
  x14 : s.getReg .x14 = W (nodeHiBit x)
  x15 : s.getReg .x15 = nodeLo0 y
  x16 : s.getReg .x16 = nodeLo1 y
  x17 : s.getReg .x17 = W (nodeHiBit y)
  x25 : s.getReg .x25 = W j
  digit : s.getMem (digitPtr g.d) = W g.e

def mergeQ (g : Param) (nonce : Nat) (x y : Node) :=
  wireCircuit 1 le_rfl KIND_BGS_NODE 0 (bgsWord1 g.pos 0 g.ow) g.idx (g.d+1) nonce [x,y]

variable {nonce : Nat} {x y : Node}

theorem mergeAsk (loc : Location g i j) (h : Merge g i j nonce s x y) :
    Amt signImage s (hQuery (mergeQ g nonce x y)) 20 fun t a _ m =>
      m = 1 ∧ Raw g t a ∧ Frame g.p s t ∧ t.pc = retPC g.d ∧
      t.getReg .x8 = W i ∧ t.getReg .x25 = W j ∧ t.getMem (digitPtr g.d) = W g.e := by
  refine (hashMergePacket codeAt_SG_hash_merge_m s h.pc KIND_BGS_NODE 0 (bgsWord1 g.pos 0 g.ow)
    g.idx (g.d+1) nonce x y h.x10 h.x11 h.x12 h.x13 h.x14 h.x15 h.x16 h.x17).conseq le_rfl ?_
  rintro t a c ⟨pc,w0,w1,w2,_,r,m,_,_,_,_,buf,rfl⟩ _
  refine ⟨20,le_rfl,le_rfl,by decide,rfl,⟨⟨w0,w1,w2⟩,buf 1 (by decide),buf 6 (by decide),buf 7 (by decide)⟩,
    Frame.ofBuf (r.mono (by decide)) m,?_,(r _ (by decide)).trans h.x8,(r _ (by decide)).trans h.x25,?_⟩
  · rw [pc,h.link,retPC]; split <;> decide
  · refine (m _ ?_).trans h.digit
    intro b hb
    rw [List.mem_singleton.mp hb]
    have d := loc.depth
    rcases (show g.d = 0 ∨ g.d = 1 by omega) with z | z <;> rw [z] <;> decide

def guardM (g : Param) (nonce : Nat) (x y : Node) := do
  let a ← hQuery (mergeQ g nonce x y)
  ftsChainSaveM g.pos 0 g.ow g.d g.idx g.e (chainNodeOf a)

/-- The merge itself costs one block. The following chain costs exactly
the depth cap, with at most 37 own cycles per step. -/
theorem mergeRun (ht : TabOK T) (loc : Location g i j) (h : Merge g i j nonce s x y)
    (sp : s.getReg .x2 = W T.F) (save : s.getMem (W (T.F+120)) = ra) :
    Amt signImage s (guardM g nonce x y) (63 + 37*cap 0 g.d)
      fun t v _ m => m = 1 + cap 0 g.d ∧ Returned g ra t v.1 v.2 ∧ Frame g.p s t := by
  unfold guardM
  refine Amt.bind (mergeAsk loc h) (by omega) ?_
  rintro t a j' m hj ⟨rfl,raw,f,pc,x8,x25,digit⟩
  obtain ⟨v,k,hk,z,r,rv,mv⟩ := headRun loc pc x8 x25 digit
  have raw' : Raw g v a := ⟨⟨(mv _).trans raw.w0,(mv _).trans raw.w1,(mv _).trans raw.w2⟩,
    (mv _).trans raw.word,(mv _).trans raw.p6,(mv _).trans raw.p7⟩
  obtain ⟨w,z',pw,args,out,fw⟩ := setupRun loc r raw'
  have fr := (f.trans ⟨rv,fun i _ => mv i⟩).trans fw
  have hc : cap 0 g.d < 128 := by
    have d := loc.depth
    rcases (show g.d = 0 ∨ g.d = 1 by omega) with h | h <;> rw [h] <;> decide
  have body := guardRun ht pw args out ((fr.regs _ (by decide)).trans sp) (fr.save ht save) loc.digit hc
  refine (Amt.steps (k1 := 17) (K := 26+37*cap 0 g.d) (z.trans z') (by omega) (by omega)
    (body.mono le_rfl ?_)).mono (by omega) (fun _ _ _ _ _ h => h)
  rintro u y _ _ _ ⟨rfl,ret,fr'⟩
  exact ⟨rfl,ret,fr.trans fr'⟩

end GuardMerge

section GuardInputs

variable {g : Param} {i j pos a b n : Nat} {s t : MachineState} {T : Tab} {x y : Node}

theorem subW (h : b ≤ a) : W a - W b = W (a-b) := by
  rw [sub_eq_iff_eq_add,ad8,Nat.sub_add_cancel h]

theorem shrW (k : Nat) (h : a < 2 ^ 64) : W a >>> k = W (a / 2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,bv_ofNat_toNat_of_lt h,Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt h)]

theorem localHdr (d : Nat) (hd : d < 3) (ha : a < 4) :
    W (1280 + d*2^28) + (W a <<< 16) = packHdr0 0 KIND_BGS_NODE 0 a d 0 0 := by
  interval_cases d <;> interval_cases a <;> decide

theorem qHeader (n : Nat) (hn : n < 128) (i : Nat) :
    (W (1280 + 2*2^28) + ((W i &&& 3#64) <<< 16)) ||| (W n <<< 33) =
      packHdr0 0 KIND_BGS_NODE 0 (i%4) 2 n 0 := by
  rw [and3,localHdr _ (by decide) (by omega),packHdr0_or_step _ _ _ _ _ hn]

theorem fWord (k : Nat) (h : a < 512) (hp : pos < 2^40) :
    ((W a >>> k) <<< 48) ||| W pos = W (bgsWord1 pos 0 (a/2^k)) := by
  rw [shrW _ (by omega),BitVec.or_comm]
  exact TopE.owner_word hp (by have := Nat.div_le_self a (2^k); omega)

shrincs_block qBranch := symRun {} (CODE_SG_ms_htip.take 1) 0x19a8#64 1
shrincs_block qJump := symRun {} ((CODE_SG_ms_htip.drop 13).take 1) 0x19dc#64 1
shrincs_block qLoad := symRun {} (fcut 1 20) 0x4744#64 20

abbrev qBase (a : Nat) := 0xc0000 + 64*a

structure Row (T : Tab) (i j pos d : Nat) (s : MachineState) : Prop where
  sp : s.getReg .x2 = W T.F
  x8 : s.getReg .x8 = W i
  x9 : s.getReg .x9 = W (T.row i)
  x18 : s.getReg .x18 = W pos
  x20 : s.getReg .x20 = W T.tip0
  x23 : s.getReg .x23 = 127#64
  x25 : s.getReg .x25 = W j
  hd : s.getMem (W (T.row i + 48)) = W (1280 + d*2^28)
  align : T.row i % 8 = 0
  range : T.row i + 56 ≤ MEMORY_BYTES

theorem qRun (pc : s.pc = 0x4744#64) (r : Row T i j pos 2 s)
    (hi : T.tip0 ≤ i) (hi' : i < 512) (hj : j < 5) (hp : pos < 2^40)
    (l : NodeAt s (W (qBase (i-T.tip0))) x)
    (h : NodeAt s (W (qBase (i-T.tip0)+32)) y)
    (d : g.d = 1) (p : g.pos = pos) (o : g.ow = (i-T.tip0)/4) (ix : g.idx = (i-T.tip0)%4)
    (digit : s.getMem (digitPtr g.d) = W g.e) :
    ∃ t, Steps signImage s 20 20 t ∧ Merge g i j j t x y ∧
      RegsPreserved gRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  let z := i-T.tip0
  have a0 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786432#64 = W (qBase z+0) := by
    rw [r.x8,r.x20,subW hi,TopE.shlN,ad8]
    apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a8 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786440#64 = W (qBase z+8) := by
    rw [r.x8,r.x20,subW hi,TopE.shlN,ad8]
    apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a16 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786448#64 = W (qBase z+16) := by
    rw [r.x8,r.x20,subW hi,TopE.shlN,ad8]
    apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a32 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786464#64 = W (qBase z+32) := by
    rw [r.x8,r.x20,subW hi,TopE.shlN,ad8]
    apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a40 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786472#64 = W (qBase z+40) := by
    rw [r.x8,r.x20,subW hi,TopE.shlN,ad8]
    apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a48 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786480#64 = W (qBase z+48) := by
    rw [r.x8,r.x20,subW hi,TopE.shlN,ad8]
    apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have al := r.align
  have ran := r.range
  have qa : qBase z % 8 = 0 := by unfold qBase; omega
  have qh : qBase z + 64 ≤ MEMORY_BYTES := by unfold qBase z MEMORY_BYTES; omega
  have run := symRun_sound qLoad (CodeAt.sub codeAt_SG_ms_f 1 20 (by decide)) s pc (by
    simp only [Result.obligs,qLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,a0,a8,a16,a32,a40,a48,r.x9,W,ad8]
    repeat' apply And.intro
    all_goals exact ok (by omega) (by omega))
  refine ⟨_,run,⟨rfl,by rw [d]; rfl,r.x8,?_,?_,?_,?_,?_,?_,?_,?_,r.x25,digit⟩,
      SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · simp only [Result.toState_getReg,qLoad.res,RegFile.get,E.eval,BinOp.eval,BitVec.reduceToNat,
      Nat.reduceMod,r.x9,W,ad8,r.hd,r.x8,r.x20,subW hi,r.x25,d,ix]
    exact qHeader j (by omega) _
  · simp only [Result.toState_getReg,qLoad.res,RegFile.get,E.eval,BinOp.eval,BitVec.reduceToNat,
      Nat.reduceMod,r.x8,r.x20,subW hi,r.x18,p,o]
    exact fWord 2 (by omega) hp
  all_goals
    simp only [Result.toState_getReg,qLoad.res,RegFile.get,E.eval,BinOp.eval,BitVec.reduceToNat,Nat.reduceMod,
      a0,a8,a16,a32,a40,a48]
    simp only [NodeAt,W,ad8,Nat.add_assoc,Nat.reduceAdd] at l h
    first | exact l.1 | exact l.2.1 | exact l.2.2 | exact h.1 | exact h.2.1 | exact h.2.2

abbrev stackWord (T : Tab) := (T.F+120,T.F+128)

structure Start (T : Tab) (s t : MachineState) : Prop where
  regs : ∀ r, t.getReg r = s.getReg r
  link : t.getMem (W (T.F+120)) = s.getReg .x1
  mem : MemEqOutside [stackWord T] s t

theorem Start.keep (r : Start T s t) (ha : a < T.F+120 ∨ T.F+128 ≤ a) (hm : a < MEMORY_BYTES) :
    t.getMem (W a) = s.getMem (W a) := by
  apply r.mem
  intro b hb
  rw [List.mem_singleton.mp hb,tn hm.le]
  exact ha

theorem Start.row {d : Nat} (h : Start T s t) (ht : TabOK T) (E : Env T s)
    (hi : T.Nd i) (atN : AtN T s i) (flag : T.few = true) (tree : T.x2 = W pos)
    (x25 : s.getReg .x25 = W j) (header : T.w i.log2 6 = W (1280+d*2^28)) :
    Row T i j pos d t := by
  have hd := log2_lt ht hi
  obtain ⟨al,up⟩ := ht.tb
  have lo : T.tb ≤ T.row i + 48 := by unfold Tab.row; omega
  have hi : T.row i + 48 < T.tb + 64*(2+T.extra) := by unfold Tab.row; omega
  have sep := (ht.tbo _ lo hi).1
  unfold Scr at sep
  refine ⟨(h.regs _).trans E.sp,(h.regs _).trans atN.1,(h.regs _).trans atN.2,
    (h.regs _).trans (E.s2.trans tree),(h.regs _).trans E.s4,?_,(h.regs _).trans x25,?_,?_,?_⟩
  · rw [h.regs,E.s7,flag]; rfl
  · exact (h.keep (by omega) (by omega)).trans ((E.tab _ hd 6 (by decide)).trans header)
  · unfold Tab.row; omega
  · unfold Tab.row; omega

theorem Start.digit (h : Start T s t) (ht : TabOK T) (hd : g.d < 2)
    (dg : s.getMem (digitPtr g.d) = W g.e) : t.getMem (digitPtr g.d) = W g.e := by
  have := ht.F
  refine (h.mem _ ?_).trans dg
  intro b hb
  rw [List.mem_singleton.mp hb]
  left
  rcases (show g.d = 0 ∨ g.d = 1 by omega) with z | z <;> rw [z] <;>
    exact lt_of_lt_of_le (b := 0x5000) (by decide) (by unfold stackWord; dsimp; omega)

theorem Start.node (h : Start T s t) (ht : TabOK T) (ha : a + 24 ≤ 0x110000)
    (nd : NodeAt s (W a) x) : NodeAt t (W a) x := by
  have := ht.F
  simp only [NodeAt,W,ad8] at nd ⊢
  exact ⟨(h.keep (by omega) (by unfold MEMORY_BYTES; omega)).trans nd.1,
    (h.keep (by omega) (by unfold MEMORY_BYTES; omega)).trans nd.2.1,
    (h.keep (by omega) (by unfold MEMORY_BYTES; omega)).trans nd.2.2⟩

theorem quarterStart (ht : TabOK T) (pc : s.pc = SG_PC_ms_htip) (sp : s.getReg .x2 = W T.F)
    (flag : s.getReg .x23 = 127#64) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = 0x4744#64 ∧ Start T s t := by
  have z := symRun_sound qBranch (CodeAt.sub codeAt_SG_ms_htip 0 1 (by decide)) s pc trivial
  have p : (qBranch.res.toState s).pc = 0x19dc#64 := by
    simp only [Result.toState_pc,qBranch.res,E.eval,CmpOp.eval,flag]; rfl
  have y := symRun_sound qJump (CodeAt.sub codeAt_SG_ms_htip 13 1 (by decide)) _ p trivial
  have code : CodeAt signImage (ad SG_PC_ms_f 0) ((CODE_ms_hjoin.drop 0).take 1) :=
    CodeAt.sub codeAt_SG_ms_f 0 1 (by decide)
  obtain ⟨t,z',pt,r,l,m⟩ := Z.save_spec ht code (qJump.res.toState (qBranch.res.toState s)) rfl sp
  exact ⟨t,(z.trans y).trans z',pt,⟨by intro i; rw [r]; cases i <;> rfl,l,m⟩⟩

/-- Only the hash buffer, the link save and the current opening slot change. -/
structure Produced (T : Tab) (i j : Nat) (s t : MachineState) (x y : Node) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  low : t.getReg .x10 = nodeLo0 x
  high : t.getReg .x11 = nodeLo1 x
  zero : t.getReg .x12 = 0#64
  bit : t.getMem (W (slot i j+24)) = W (nodeHiBit x)
  mid : NodeAt t (W (slot i j)) y
  regs : RegsPreserved Z.hCl s t
  mem : MemEqOutside (stackWord T :: gArea (slot i j)) s t

theorem finishMerge {u v : MachineState} {k nonce : Nat} (ht : TabOK T) (loc : Location g i j)
    (start : Start T s u) (sp : s.getReg .x2 = W T.F)
    (pre : Steps signImage s k k v) (r : RegsPreserved gRegs u v) (m : ∀ a, v.getMem a = u.getMem a)
    (h : Merge g i j nonce v x y) :
    Amt signImage s (guardM g nonce x y) (k + (63 + 37*cap 0 g.d))
      fun t v _ b => b = 1 + cap 0 g.d ∧ Produced T i j s t v.1 v.2 := by
  have body := mergeRun ht loc h ((r _ (by decide)).trans ((start.regs _).trans sp)) ((m _).trans start.link)
  refine Amt.steps (k1 := k) pre le_rfl le_rfl (body.mono le_rfl ?_)
  rintro t y _ _ _ ⟨rfl,a,f⟩
  refine ⟨rfl,a.pc,a.low,a.high,a.zero,by rw [← loc.ptr]; exact a.bit,by rw [← loc.ptr]; exact a.mid,?_,?_⟩
  · intro l hl
    by_cases e : l = .x1
    · rw [e]; exact a.link
    have ne : l ∉ gRegs := by exact fun z => (List.mem_cons.mp z).elim e hl
    exact (f.regs _ ne).trans ((r _ ne).trans (start.regs _))
  · intro a ha
    have fm := f.mem
    rw [loc.ptr] at fm
    exact (fm a fun b hb => ha b (List.mem_cons_of_mem _ hb)).trans
      ((m a).trans (start.mem a fun b hb => ha b (by rw [List.mem_singleton.mp hb]; simp)))


/-- F dispatch from the shared tip entry through the return to append. -/
theorem quarter_spec (ht : TabOK T) (E : Env T s) (pc : s.pc = SG_PC_ms_htip)
    (flag : T.few = true) (tree : T.x2 = W pos) (hp : pos < 2^40)
    (header : T.w i.log2 6 = W (1280+2*2^28)) (atN : AtN T s i)
    (x25 : s.getReg .x25 = W j) (hj : j < 5) (lo : T.tip0 ≤ i) (hi : i < 2*T.tip0)
    (bound : T.tip0 ≤ 256) (mult : T.tip0 % 4 = 0)
    (tops : List (Node × Node)) (ds : List Nat)
    (dg : ds.getD 1 0 ≤ cap 0 1) (digit : s.getMem (digitPtr 1) = W (ds.getD 1 0))
    (l : NodeAt s (W (qBase (i-T.tip0))) (tops.getD (i-T.tip0) 0).1)
    (r : NodeAt s (W (qBase (i-T.tip0)+32)) (tops.getD (i-T.tip0) 0).2) :
    Amt signImage s (tipP (ftsCtx pos tops ds) 0 (i-T.tip0) j) 308 fun t e _ m =>
      m = 7 ∧ Produced T i j s t e.v e.mid ∧ e.li = 0 ∧ e.ri = 0 := by
  obtain ⟨al,lb,ub,_⟩ := slot_room (i := i) (j := j) (by omega) (by omega)
  let g : Param := ⟨pos,(i-T.tip0)/4,1,(i-T.tip0)%4,ds.getD 1 0,slot i j,
    dg.trans_lt (by decide),al,lb,ub⟩
  have loc : Location g i j := ⟨show 1 < 2 by decide,dg,show (i-T.tip0)%4 = i%4 by omega,rfl⟩
  have hi' := ht.tip0
  obtain ⟨t,z,pt,start⟩ := quarterStart ht pc E.sp (by rw [E.s7,flag]; rfl)
  have row := start.row ht E ⟨by omega,hi⟩ atN flag tree x25 header
  obtain ⟨v,z',a,rv,mv⟩ := qRun (g := g) pt row lo (by omega) hj hp
    (start.node ht (by unfold qBase; omega) l) (start.node ht (by unfold qBase; omega) r)
    rfl rfl rfl rfl (start.digit (g := g) ht loc.depth digit)
  have body := finishMerge ht loc start E.sp (z.trans z') rv mv a
  change Amt signImage s (guardM g j (tops.getD (i-T.tip0) 0).1 (tops.getD (i-T.tip0) 0).2)
    308 _ at body
  have eq : tipP (ftsCtx pos tops ds) 0 (i-T.tip0) j =
      (guardM g j (tops.getD (i-T.tip0) 0).1 (tops.getD (i-T.tip0) 0).2 >>= fun v =>
        pure (PEnt.mk v.1 0 0 v.2)) := by
    rw [guardM,bind_assoc]
    rfl
  rw [eq]
  refine Amt.bind body le_rfl ?_
  rintro t y _ _ _ ⟨rfl,p⟩
  exact Amt.pure ⟨rfl,p,rfl,rfl⟩

end GuardInputs

section GuardJoin

variable {i j pos a b n d l r : Nat} {s t u : MachineState} {T : Tab} {x y : Node}

shrincs_block jEnter := symRun {} ((CODE_SG_ms_hjoin.drop 1).take 1) 0x1970#64 1
shrincs_block jFirst := symRun {} (fcut 29 2) 0x47b4#64 2
shrincs_block jCheck := symRun {} (fcut 31 2) 0x47bc#64 2
shrincs_block jLoad := symRun {} (fcut 33 18) 0x47c4#64 18
shrincs_block jHalf := symRun {} (fcut 51 8) 0x480c#64 8
shrincs_block jOwner := symRun {} (fcut 100 5) 0x48d0#64 5
shrincs_block jRet := symRun {} (fcut 105 2) 0x48e4#64 2

abbrev linkPair (l r : Nat) := W (l + 2^16*r)

theorem leftOff (hl : l < 32) (hr : r < 32) :
    (linkPair l r <<< 48) >>> 43 = W (32*l) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega),Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem rightOff (hl : l < 32) (hr : r < 32) :
    (linkPair l r >>> 16) <<< 5 = W (32*r) := by
  rw [linkPair,shrW _ (by omega),TopE.shlN]
  apply congrArg (BitVec.ofNat 64); omega

/-- Each child index selects an endpoint bit from the same slot that
contains the opening. The two low words come from the ordinary entries. -/
structure Child (s : MachineState) (a i l : Nat) (x : Node) : Prop where
  bound : l < 32
  al : a % 8 = 0
  hi : a+16 ≤ 0x640000
  low : s.getMem (W a) = nodeLo0 x
  high : s.getMem (W (a+8)) = nodeLo1 x
  bit : s.getMem (W (slot i l+24)) = W (nodeHiBit x)

theorem Child.keep (h : Child s a i l x) (hi : i < 512) (ht : TabOK T) (z : Start T s t) :
    Child t a i l x := by
  have := ht.F
  have up := h.hi
  have hb := (slot_room hi h.bound).2.2.1
  refine ⟨h.bound,h.al,h.hi,?_,?_,?_⟩
  · exact (z.keep (by omega) (by unfold MEMORY_BYTES; omega)).trans h.low
  · exact (z.keep (by omega) (by unfold MEMORY_BYTES; omega)).trans h.high
  · exact (z.keep (by omega) (by unfold MEMORY_BYTES; omega)).trans h.bit

structure Loaded (s : MachineState) (T : Tab) (i j pos d : Nat) (x y : Node) : Prop where
  pc : s.pc = if i < T.tip0/2 then 0x48d0#64 else 0x480c#64
  sp : s.getReg .x2 = W T.F
  x5 : s.getReg .x5 = W (T.tip0/2)
  x8 : s.getReg .x8 = W i
  x10 : s.getReg .x10 = W (1280 + d*2^28)
  x12 : s.getReg .x12 = nodeLo0 x
  x13 : s.getReg .x13 = nodeLo1 x
  x14 : s.getReg .x14 = W (nodeHiBit x)
  x15 : s.getReg .x15 = nodeLo0 y
  x16 : s.getReg .x16 = nodeLo1 y
  x17 : s.getReg .x17 = W (nodeHiBit y)
  x18 : s.getReg .x18 = W pos
  x20 : s.getReg .x20 = W T.tip0
  x25 : s.getReg .x25 = W j

theorem jumpJoin (ht : TabOK T) (pc : s.pc = SG_PC_ms_hjoin) (sp : s.getReg .x2 = W T.F) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = 0x47b4#64 ∧ Start T s t := by
  have code : CodeAt signImage (ad SG_PC_ms_search 381) ((CODE_ms_hjoin.drop 0).take 1) :=
    CodeAt.sub codeAt_SG_ms_hjoin 0 1 (by decide)
  obtain ⟨v,z,p,rv,lv,mv⟩ := Z.save_spec ht code s pc sp
  have y := symRun_sound jEnter (CodeAt.sub codeAt_SG_ms_hjoin 1 1 (by decide)) v p trivial
  exact ⟨_,z.trans y,rfl,⟨by intro i; rw [← rv]; cases i <;> rfl,lv,mv⟩⟩

theorem checkJoin (ht : TabOK T) (pc : s.pc = 0x47b4#64) (row : Row T i j pos d s)
    (lo : T.tip0/4 ≤ i) (hi : i < T.tip0)
    (ha : s.getReg .x10 = W a) (lft : Child s a (2*i) l x) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = 0x47c4#64 ∧ t.getReg .x12 = nodeLo0 x ∧
      RegsPreserved [.x5,.x12] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have up := lft.hi
  have z := symRun_sound jFirst (CodeAt.sub codeAt_SG_ms_f 29 2 (by decide)) s pc (by
    simp only [Result.obligs,jFirst.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ha,BitVec.add_zero]
    exact ok lft.al (by unfold MEMORY_BYTES; omega))
  let v := jFirst.res.toState s
  have pv : v.pc = 0x47bc#64 := by
    simp only [v,Result.toState_pc,jFirst.res,E.eval,CmpOp.eval,row.x23]; rfl
  have y := symRun_sound jCheck (CodeAt.sub codeAt_SG_ms_f 31 2 (by decide)) v pv trivial
  have hb := ht.tip0
  have x8 : v.getReg .x8 = W i := row.x8
  have x20 : v.getReg .x20 = W T.tip0 := row.x20
  refine ⟨_,z.trans y,?_,?_,?_,fun _ => rfl⟩
  · simp only [Result.toState_pc,jCheck.res,E.eval,BinOp.eval,CmpOp.eval,x8,x20,
      BitVec.ult,BitVec.toNat_ushiftRight,BitVec.reduceToNat,Nat.reduceMod,
      Nat.shiftRight_eq_div_pow,bv_ofNat_toNat_of_lt (show i < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show T.tip0 < 2^64 by omega),decide_eq_true_eq,if_neg (Nat.not_lt.mpr lo)]
  · change v.getReg .x12 = _
    simp only [v,Result.toState_getReg,jFirst.res,RegFile.get,E.eval,ha,lft.low]
  · intro r hr
    cases r <;> first | rfl | simp at hr



theorem loadJoin (ht : TabOK T) (pc : s.pc = 0x47c4#64) (row : Row T i j pos d s)
    (hi : i < 256) (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = nodeLo0 x) (pair : s.getMem (W (T.F+128)) = linkPair l r)
    (L : Child s a (2*i) l x) (R : Child s b (2*i+1) r y) :
    ∃ t, Steps signImage s 18 18 t ∧ Loaded t T i j pos d x y ∧
      RegsPreserved gRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have cl : W (32*l) + (W i <<< 11) + 6553624#64 = W (slot (2*i) l+24) := by
    rw [TopE.shlN,ad8,ad8]
    apply congrArg (BitVec.ofNat 64); unfold slot; omega
  have cr : W (32*r) + (W i <<< 11) + 6554648#64 = W (slot (2*i+1) r+24) := by
    rw [TopE.shlN,ad8,ad8]
    apply congrArg (BitVec.ofNat 64); unfold slot; omega
  have al := L.al; have ar := R.al; have ul := L.hi; have ur := R.hi
  obtain ⟨la,_,lu,_⟩ := slot_room (i := 2*i) (by omega) L.bound
  obtain ⟨ra,_,ru,_⟩ := slot_room (i := 2*i+1) (by omega) R.bound
  have fa := ht.F
  have ta := row.align; have tu := row.range
  have left := leftOff L.bound R.bound
  have right := rightOff L.bound R.bound
  have z := symRun_sound jLoad (CodeAt.sub codeAt_SG_ms_f 33 18 (by decide)) s pc (by
    simp only [Result.obligs,jLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,row.x8,row.x9,row.sp,ha,hb,BitVec.add_zero,ad8,pair,left,right,cl,cr]
    repeat' apply And.intro
    all_goals exact ok (by omega) (by unfold MEMORY_BYTES at *; omega))
  have bd := ht.tip0
  have shift : W T.tip0 >>> 1 = W (T.tip0/2) := shrW _ (by omega)
  refine ⟨_,z,⟨?_,row.sp,?_,row.x8,?_,x12,?_,?_,?_,?_,?_,row.x18,row.x20,row.x25⟩,
      SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · simp only [Result.toState_pc,jLoad.res,E.eval,BinOp.eval,CmpOp.eval,row.x8,row.x20,
      BitVec.reduceToNat,Nat.reduceMod,shift,BitVec.ult,decide_eq_true_eq,
      bv_ofNat_toNat_of_lt (show i < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show T.tip0/2 < 2^64 by omega)]
  · change s.getReg .x20 >>> 1 = _; rw [row.x20,shift]
  all_goals
    simp only [Result.toState_getReg,jLoad.res,RegFile.get,E.eval,BinOp.eval,BitVec.reduceToNat,Nat.reduceMod,
      row.x8,row.x9,row.sp,ha,hb,ad8,pair,left,right,cl,cr]
    first | exact row.hd | exact L.high | exact L.bit | exact R.low | exact R.high | exact R.bit

theorem joinInputs (ht : TabOK T) (E : Env T s) (pc : s.pc = SG_PC_ms_hjoin)
    (flag : T.few = true) (tree : T.x2 = W pos) (header : T.w i.log2 6 = W (1280+d*2^28))
    (atN : AtN T s i) (x25 : s.getReg .x25 = W j)
    (lo : T.tip0/4 ≤ i) (hi : i < T.tip0) (bd : T.tip0 ≤ 256) (i2 : 2 ≤ i)
    (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (pair : s.getMem (W (T.F+128)) = linkPair l r)
    (L : Child s a (2*i) l x) (R : Child s b (2*i+1) r y) :
    ∃ t u, Steps signImage s 24 24 u ∧ Start T s t ∧ Loaded u T i j pos d x y ∧
      RegsPreserved gRegs t u ∧ ∀ z, u.getMem z = t.getMem z := by
  obtain ⟨t,z,pt,start⟩ := jumpJoin ht pc E.sp
  have row := start.row ht E ⟨i2,by omega⟩ atN flag tree x25 header
  have lt := L.keep (by omega) ht start
  have rt := R.keep (by omega) ht start
  have t10 := (start.regs _).trans ha
  have t11 := (start.regs _).trans hb
  obtain ⟨v,z',pv,v12,rv,mv⟩ := checkJoin ht pt row lo hi t10 lt
  have row' : Row T i j pos d v :=
    ⟨(rv _ (by decide)).trans row.sp,(rv _ (by decide)).trans row.x8,(rv _ (by decide)).trans row.x9,
    (rv _ (by decide)).trans row.x18,(rv _ (by decide)).trans row.x20,(rv _ (by decide)).trans row.x23,
    (rv _ (by decide)).trans row.x25,(mv _).trans row.hd,row.align,row.range⟩
  have lift : ∀ {a i l x}, Child t a i l x → Child v a i l x :=
    fun h => ⟨h.bound,h.al,h.hi,(mv _).trans h.low,(mv _).trans h.high,(mv _).trans h.bit⟩
  have := ht.F
  have vp := (mv _).trans ((start.keep (a := T.F+128) (by omega) (by omega)).trans pair)
  obtain ⟨u,z'',ld,ru,mu⟩ := loadJoin ht pv row' (by omega) ((rv _ (by decide)).trans t10)
    ((rv _ (by decide)).trans t11) v12 vp (lift lt) (lift rt)
  exact ⟨t,u,(z.trans z').trans z'',start,ld,rv.trans ru (by decide) (fun _ z => z),
    fun a => (mu a).trans (mv a)⟩


theorem halfLoad {g : Param} (ld : Loaded s T i j pos 1 x y)
    (lo : T.tip0/2 ≤ i) (hi : i < 256) (hp : pos < 2^40)
    (d : g.d = 0) (p : g.pos = pos) (o : g.ow = (i-T.tip0/2)/2) (ix : g.idx = (i-T.tip0/2)%2)
    (digit : s.getMem (digitPtr g.d) = W g.e) :
    ∃ t, Steps signImage s 8 8 t ∧ Merge g i j 0 t x y ∧
      RegsPreserved gRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have z := symRun_sound jHalf (CodeAt.sub codeAt_SG_ms_f 51 8 (by decide)) s
    (ld.pc.trans (if_neg (Nat.not_lt.mpr lo))) trivial
  refine ⟨_,z,⟨rfl,by rw [d]; rfl,ld.x8,?_,?_,ld.x12,ld.x13,ld.x14,ld.x15,ld.x16,ld.x17,ld.x25,digit⟩,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  · simp only [Result.toState_getReg,jHalf.res,RegFile.get,E.eval,BinOp.eval,BitVec.reduceToNat,
      Nat.reduceMod,ld.x10,ld.x5,ld.x8,subW lo,and1,d,ix]
    exact localHdr 1 (by decide) (by omega)
  · simp only [Result.toState_getReg,jHalf.res,RegFile.get,E.eval,BinOp.eval,BitVec.reduceToNat,
      Nat.reduceMod,ld.x5,ld.x8,subW lo,ld.x18,p,o]
    exact fWord 1 (by omega) hp

/-- A half consumes both quarter endpoint bits and retains its own
opening at depth zero. The caller restores the child indices before returning to word 63. -/
theorem half_spec (ht : TabOK T) (E : Env T s) (pc : s.pc = SG_PC_ms_hjoin)
    (flag : T.few = true) (tree : T.x2 = W pos) (hp : pos < 2^40)
    (header : T.w i.log2 6 = W (1280+1*2^28)) (atN : AtN T s i)
    (x25 : s.getReg .x25 = W j) (hj : j < 24)
    (lo : T.tip0/2 ≤ i) (hi : i < T.tip0) (bd : T.tip0 ≤ 256) (minT : 64 ≤ T.tip0)
    (mult : T.tip0 % 4 = 0)
    (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (pair : s.getMem (W (T.F+128)) = linkPair l r)
    (left right : PSt)
    (L : Child s a (2*i) l (left.at' l)) (R : Child s b (2*i+1) r (right.at' r))
    (tops : List (Node × Node)) (ds : List Nat)
    (dg : ds.getD 0 0 ≤ cap 0 0) (digit : s.getMem (digitPtr 0) = W (ds.getD 0 0)) :
    Amt signImage s (askP (ftsCtx pos tops ds) 1 (i-T.tip0/2) left right (l,r)) 280 fun t e _ m =>
      m = 6 ∧ Produced T i j s t e.v e.mid ∧ e.li = l ∧ e.ri = r := by
  obtain ⟨al,lb,ub,_⟩ := slot_room (i := i) (j := j) (by omega) (by omega)
  let g : Param := ⟨pos,(i-T.tip0/2)/2,0,(i-T.tip0/2)%2,ds.getD 0 0,slot i j,
    dg.trans_lt (by decide),al,lb,ub⟩
  have loc : Location g i j := ⟨show 0 < 2 by decide,dg,show (i-T.tip0/2)%2 = i%2 by omega,rfl⟩
  obtain ⟨t,u,z,start,ld,ru,mu⟩ := joinInputs ht E pc flag tree header atN x25
    (by omega) hi bd (by omega) ha hb pair L R
  have e := start.digit (g := g) ht loc.depth digit
  obtain ⟨v,z',a,rv,mv⟩ := halfLoad (g := g) ld lo (by omega) hp rfl rfl rfl rfl ((mu _).trans e)
  have body := finishMerge ht loc start E.sp (z.trans z') (ru.trans rv (fun _ z => z) (fun _ z => z))
    (fun a => (mv a).trans (mu a)) a
  change Amt signImage s (guardM g 0 (left.at' l) (right.at' r)) 280 _ at body
  have eq : askP (ftsCtx pos tops ds) 1 (i-T.tip0/2) left right (l,r) =
      (guardM g 0 (left.at' l) (right.at' r) >>= fun v => pure (PEnt.mk v.1 l r v.2)) := by
    rw [guardM,bind_assoc]
    rfl
  rw [eq]
  refine Amt.bind body le_rfl ?_
  rintro t y _ _ _ ⟨rfl,p⟩
  exact Amt.pure ⟨rfl,p,rfl,rfl⟩


structure OwnerCall (s : MachineState) (pos ow : Nat) (x y : Node) : Prop where
  pc : s.pc = SG_PC_hash_merge_m
  link : s.getReg .x1 = 0x48e4#64
  x10 : s.getReg .x10 = packHdr0 0 KIND_BGS_NODE 0 0 0 0 0
  x11 : s.getReg .x11 = W (bgsWord1 pos 0 ow)
  x12 : s.getReg .x12 = nodeLo0 x
  x13 : s.getReg .x13 = nodeLo1 x
  x14 : s.getReg .x14 = W (nodeHiBit x)
  x15 : s.getReg .x15 = nodeLo0 y
  x16 : s.getReg .x16 = nodeLo1 y
  x17 : s.getReg .x17 = W (nodeHiBit y)

theorem ownerLoad (ld : Loaded s T i j pos 0 x y) (lo : T.tip0/4 ≤ i) (hi : i < T.tip0/2)
    (bd : T.tip0 ≤ 256) (hp : pos < 2^40) :
    ∃ t, Steps signImage s 5 5 t ∧ OwnerCall t pos (i-T.tip0/4) x y ∧
      RegsPreserved gRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have z := symRun_sound jOwner (CodeAt.sub codeAt_SG_ms_f 100 5 (by decide)) s
    (ld.pc.trans (if_pos hi)) trivial
  refine ⟨_,z,⟨rfl,rfl,ld.x10,?_,ld.x12,ld.x13,ld.x14,ld.x15,ld.x16,ld.x17⟩,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  have sh : W T.tip0 >>> 2 = W (T.tip0/4) := shrW _ (by omega)
  simp only [Result.toState_getReg,jOwner.res,RegFile.get,E.eval,BinOp.eval,BitVec.reduceToNat,
    Nat.reduceMod,ld.x20,ld.x8,ld.x18,sh,subW lo]
  rw [BitVec.or_comm]
  exact TopE.owner_word hp (by omega)

theorem ownerRet {a : BitVec 256} (ht : TabOK T) (pc : s.pc = 0x48e4#64) (sp : s.getReg .x2 = W T.F)
    (out : Answer s a) :
    ∃ t, Steps signImage s 15 18 t ∧ t.pc = s.getMem (W (T.F+120)) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (W (T.F+120)) ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧
      RegsPreserved gRegs s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have := ht.F
  have z := symRun_sound jRet (CodeAt.sub codeAt_SG_ms_f 105 2 (by decide)) s pc (by
    simp only [Result.obligs,jRet.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp,ad8]
    exact ok (by omega) (by omega))
  let v := jRet.res.toState s
  have link : v.getReg .x1 = s.getMem (W (T.F+120)) := by
    simp only [v,Result.toState_getReg,jRet.res,RegFile.get,E.eval,BinOp.eval,sp,ad8]
  obtain ⟨t,y,p,l,h,b,r,m⟩ := houtNodeM_spec codeAt_SG_hout_nodem v rfl a out.w0 out.w1 out.w2
  rw [merkle_hiBit_zero (inMerkle_merkleNodeOf a)] at b
  refine ⟨t,z.trans y,by rw [p,link],(r _ (by decide)).trans link,l,h,b,?_,m⟩
  exact (SymState.regsPreserved (st := jRet.res.st) (clob := gRegs) rfl s _).trans r (fun _ z => z) (by decide)

structure PlainOut (T : Tab) (s t : MachineState) (x : Node) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  low : t.getReg .x10 = nodeLo0 x
  high : t.getReg .x11 = nodeLo1 x
  zero : t.getReg .x12 = 0#64
  bit : nodeHiBit x = 0
  regs : RegsPreserved Z.hCl s t
  mem : MemEqOutside [gBuf,stackWord T] s t

theorem ownerBody {v : MachineState} (ht : TabOK T) (start : Start T s t)
    (sp : s.getReg .x2 = W T.F) (h : OwnerCall v pos i x y)
    (r : RegsPreserved gRegs t v) (m : ∀ a, v.getMem a = t.getMem a) :
    Amt signImage v (hQuery (wireRootN pos i 0 x y)) 38
      fun u a _ b => b = 1 ∧ PlainOut T s u (merkleNodeOf a) := by
  have merge := hashMergeN_spec codeAt_SG_hash_merge_m v h.pc KIND_BGS_NODE 0
    (bgsWord1 pos 0 i) 0 0 0 x y h.x10 h.x11 h.x12 h.x13 h.x14 h.x15 h.x16 h.x17
  refine (SimRun.then_steps_var (M := 15) merge ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro w a c ⟨p,w0,w1,w2,_,rw',mw,rfl⟩ _
  have pc : w.pc = 0x48e4#64 := by rw [p,h.link]; decide
  have sp' := (rw' _ (by decide : Reg.x2 ∉ hashMergeMClob)).trans
    ((r _ (by decide)).trans ((start.regs _).trans sp))
  obtain ⟨u,z,pu,link,l,h,b,ru,mu⟩ := ownerRet ht pc sp' ⟨w0,w1,w2⟩
  have sav : w.getMem (W (T.F+120)) = s.getReg .x1 := by
    have := ht.F
    rw [mw _ (by intro a ha; rw [List.mem_singleton.mp ha,tn (by omega)]; right; change 0x1060 ≤ _; omega),
      m,start.link]
  rw [sav] at link pu
  refine ⟨_,_,u,le_rfl,z,38,le_rfl,by decide,by decide,rfl,pu,l,h,b,
    merkle_hiBit_zero (inMerkle_merkleNodeOf a),?_,?_⟩
  · intro l hl
    by_cases eq : l = .x1
    · rw [eq]; exact link
    have ne : l ∉ gRegs := fun z => (List.mem_cons.mp z).elim eq hl
    exact (ru _ ne).trans ((rw'.mono (by decide : ∀ j ∈ hashMergeMClob, j ∈ gRegs) l ne).trans
      ((r _ ne).trans (start.regs _)))
  · intro a ha
    rw [mu,mw _ (fun b hb => ha b (by rw [List.mem_singleton.mp hb]; exact List.mem_cons_self)),m]
    exact start.mem _ fun b hb => ha b (List.mem_cons_of_mem _ hb)


/-- The owner join sees both high bits but has no nonce or extra steps. -/
theorem owner_spec (ht : TabOK T) (E : Env T s) (pc : s.pc = SG_PC_ms_hjoin)
    (flag : T.few = true) (tree : T.x2 = W pos) (hp : pos < 2^40)
    (header : T.w i.log2 6 = W 1280) (atN : AtN T s i)
    (x25 : s.getReg .x25 = W j)
    (lo : T.tip0/4 ≤ i) (hi : i < T.tip0/2) (bd : T.tip0 ≤ 256) (minT : 64 ≤ T.tip0)
    (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (pair : s.getMem (W (T.F+128)) = linkPair l r)
    (left right : PSt)
    (L : Child s a (2*i) l (left.at' l)) (R : Child s b (2*i+1) r (right.at' r))
    (tops : List (Node × Node)) (ds : List Nat) :
    Amt signImage s (askP (ftsCtx pos tops ds) 2 (i-T.tip0/4) left right (l,r)) 67 fun t e _ m =>
      m = 1 ∧ PlainOut T s t e.v ∧ e.mid = 0 ∧ e.li = l ∧ e.ri = r := by
  obtain ⟨t,u,z,start,ld,ru,mu⟩ := joinInputs (d := 0) ht E pc flag tree header atN x25
    lo (by omega) bd (by omega) ha hb pair L R
  obtain ⟨v,z',a,rv,mv⟩ := ownerLoad ld lo hi bd hp
  have body := ownerBody ht start E.sp a (ru.trans rv (fun _ z => z) (fun _ z => z))
    (fun p => (mv p).trans (mu p))
  simp only [askP,ftsCtx,pure_bind]
  refine Amt.steps (k1 := 29) (K := 38) (z.trans z') le_rfl le_rfl (Amt.bind body le_rfl ?_)
  rintro t y _ _ _ ⟨rfl,p⟩
  exact Amt.pure ⟨rfl,p,rfl,rfl,rfl⟩

end GuardJoin

section GuardHigh

variable {i j pos a b k idx l r : Nat} {s t : MachineState} {T : Tab} {x y : Node}

shrincs_block jBack := symRun {} (fcut 107 1) 0x48ec#64 1
shrincs_block jHigh := symRun {} ((CODE_SG_ms_hjoin.drop 2).take 9) 0x1974#64 9

theorem upperStart (ht : TabOK T) (pc : s.pc = 0x47b4#64) (flag : s.getReg .x23 = 127#64)
    (x8 : s.getReg .x8 = W i) (x20 : s.getReg .x20 = W T.tip0) (hi : i < T.tip0/4)
    (x10 : s.getReg .x10 = W a) (al : a % 8 = 0) (up : a+16 ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = 0x1974#64 ∧ t.getReg .x12 = s.getMem (W a) ∧
      RegsPreserved [.x5,.x12] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have z := symRun_sound jFirst (CodeAt.sub codeAt_SG_ms_f 29 2 (by decide)) s pc (by
    simp only [Result.obligs,jFirst.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x10,BitVec.add_zero]
    exact ok al (by omega))
  let v := jFirst.res.toState s
  have pv : v.pc = 0x47bc#64 := by
    simp only [v,Result.toState_pc,jFirst.res,E.eval,CmpOp.eval,flag]; rfl
  have y := symRun_sound jCheck (CodeAt.sub codeAt_SG_ms_f 31 2 (by decide)) v pv trivial
  have bd := ht.tip0
  have p : (jCheck.res.toState v).pc = 0x48ec#64 := by
    have vx : v.getReg .x8 = W i := x8
    have vt : v.getReg .x20 = W T.tip0 := x20
    simp only [Result.toState_pc,jCheck.res,E.eval,BinOp.eval,CmpOp.eval,vx,vt,BitVec.ult,
      BitVec.toNat_ushiftRight,BitVec.reduceToNat,Nat.reduceMod,Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (show i < 2^64 by omega),bv_ofNat_toNat_of_lt (show T.tip0 < 2^64 by omega),
      decide_eq_true_eq,if_pos hi]
  have jump := symRun_sound jBack (CodeAt.sub codeAt_SG_ms_f 107 1 (by decide)) _ p trivial
  refine ⟨_,(z.trans y).trans jump,rfl,?_,?_,fun _ => rfl⟩
  · change v.getReg .x12 = _
    simp only [v,Result.toState_getReg,jFirst.res,RegFile.get,E.eval,x10]
  · intro r hr
    cases r <;> first | rfl | simp at hr

theorem upperArgs (pc : s.pc = 0x1974#64) (x8 : s.getReg .x8 = W i)
    (x9 : s.getReg .x9 = W (T.row i)) (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = nodeLo0 x) (x18 : s.getReg .x18 = T.x2)
    (ha : a % 8 = 0 ∧ a+16 ≤ MEMORY_BYTES) (hb : b % 8 = 0 ∧ b+16 ≤ MEMORY_BYTES)
    (hr : T.row i % 8 = 0 ∧ T.row i + 56 ≤ MEMORY_BYTES)
    (tab : s.getMem (W (T.row i+48)) = T.w i.log2 6) (hx : Val s a x) (hy : Val s b y) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = ad SG_PC_ms_search 392 ∧
      t.getReg .x10 = T.hdJ i ∧ t.getReg .x11 = T.x2 ∧
      (t.getReg .x12 = nodeLo0 x ∧ t.getReg .x13 = nodeLo1 x ∧ t.getReg .x14 = W (nodeHiBit x)) ∧
      (t.getReg .x15 = nodeLo0 y ∧ t.getReg .x16 = nodeLo1 y ∧ t.getReg .x17 = W (nodeHiBit y)) ∧
      RegsPreserved Z.hCl s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have z := symRun_sound jHigh (CodeAt.sub codeAt_SG_ms_hjoin 2 9 (by decide)) s pc (by
    simp only [Result.obligs,jHigh.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x9,x10,x11,BitVec.add_zero,ad8]
    repeat' apply And.intro
    all_goals exact ok (by omega) (by omega))
  refine ⟨_,z,rfl,?_,x18,⟨x12,?_,by rw [hx.2.2]; rfl⟩,⟨?_,?_,by rw [hy.2.2]; rfl⟩,
    SymState.regsPreserved rfl _ _,fun _ => rfl⟩
  all_goals
    simp only [Result.toState_getReg,jHigh.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,x8,x9,x10,x11,ad8,tab,hx.2.1,hy.1,hy.2.1,Tab.hdJ]


theorem upperHash (ht : TabOK T) (E : Env T s) (pc : s.pc = SG_PC_ms_hjoin)
    (flag : T.few = true) (hi : i < T.tip0/4) (nd : T.Nd i) (atN : AtN T s i)
    (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (ba : a % 8 = 0 ∧ a+16 ≤ T.F) (bb : b % 8 = 0 ∧ b+16 ≤ T.F)
    (hx : Val s a x) (hy : Val s b y) {q : Node → Node → Query} (ask : IsAsk q (T.hdJ i) T.x2) :
    Amt signImage s (hQuery (q x y)) 55 fun t answer _ m => m = 1 ∧ PlainOut T s t (merkleNodeOf answer) := by
  obtain ⟨t,z,pt,start⟩ := jumpJoin ht pc E.sp
  have f := ht.F
  obtain ⟨u,z',pu,u12,ru,mu⟩ := upperStart ht pt (by rw [start.regs,E.s7,flag]; rfl)
    ((start.regs _).trans atN.1) ((start.regs _).trans E.s4) hi ((start.regs _).trans ha) ba.1 (by omega)
  have rg : ∀ i, i ∉ [Reg.x5,.x12] → u.getReg i = s.getReg i :=
    fun i hi => (ru i hi).trans (start.regs i)
  have val : ∀ {p x}, p+16 ≤ T.F → Val s p x → Val u p x := by
    intro p x up h
    exact ⟨(mu _).trans ((start.keep (by omega) (by omega)).trans h.1),
      (mu _).trans ((start.keep (by omega) (by omega)).trans h.2.1),h.2.2⟩
  have hd := log2_lt ht nd
  have tb := ht.tb
  have tab : u.getMem (W (T.row i+48)) = T.w i.log2 6 := by
    have sep := (ht.tbo (T.row i+48) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at sep
    exact (mu _).trans ((start.keep (by omega) (by unfold Tab.row; omega)).trans (E.tab _ hd 6 (by decide)))
  obtain ⟨v,z'',pv,v10,v11,vx,vy,rv,mv⟩ := upperArgs pu ((rg _ (by decide)).trans atN.1)
    ((rg _ (by decide)).trans atN.2) ((rg _ (by decide)).trans ha) ((rg _ (by decide)).trans hb)
    (u12.trans ((start.keep (by omega) (by omega)).trans hx.1)) ((rg _ (by decide)).trans E.s2)
    ⟨ba.1,by omega⟩ ⟨bb.1,by omega⟩ (by unfold Tab.row; constructor <;> omega)
    tab (val ba.2 hx) (val bb.2 hy)
  have suf : CodeAt signImage (ad SG_PC_ms_search 383) (CODE_ms_hjoin.drop 2) :=
    CodeAt.sub codeAt_SG_ms_hjoin 2 13 (by decide)
  have tail := Z.tail_spec TopE.srAt_sign.toSrShared ht (p := 392)
    (Z.callAt suf 9 656 0x420000ef#32 _ rfl rfl (by decide) (by decide))
    (Z.callAt suf 10 643 0x3e8000ef#32 _ rfl rfl (by decide) (by decide))
    (by have := CodeAt.sub suf 11 2 (by decide); rw [Z.adad] at this; exact this)
    v pv ((rv _ (by decide)).trans ((rg _ (by decide)).trans E.sp))
    ((mv _).trans ((mu _).trans start.link)) (q := q) (by rw [v10,v11]; exact ask) vx vy
  refine Amt.steps (k1 := 16) (K := 39) ((z.trans z').trans z'') le_rfl le_rfl (tail.mono le_rfl ?_)
  rintro w a _ _ _ ⟨rfl,pw,link,l,h,b,r,m⟩
  refine ⟨rfl,pw,l,h,b,merkle_hiBit_zero (inMerkle_merkleNodeOf a),?_,?_⟩
  · intro j hj
    by_cases e : j = .x1
    · rw [e]; exact link
    exact (r _ (by simp [e,hj])).trans ((rv _ hj).trans (rg _ (fun h => hj
      ((by decide : ∀ j ∈ [Reg.x5,.x12], j ∈ Z.hCl) j h))))
  · intro a ha'
    rw [m _ (fun b hb => ha' b (by rw [List.mem_singleton.mp hb]; exact List.mem_cons_self)),mv,mu]
    exact start.mem _ fun b hb => ha' b (List.mem_cons_of_mem _ hb)

theorem merkle_spec (ht : TabOK T) (E : Env T s) (pc : s.pc = SG_PC_ms_hjoin)
    (flag : T.few = true) (hi : i < T.tip0/4) (nd : T.Nd i) (atN : AtN T s i)
    (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (ba : a % 8 = 0 ∧ a+16 ≤ T.F) (bb : b % 8 = 0 ∧ b+16 ≤ T.F)
    (left right : PSt) (hx : Val s a (left.at' l)) (hy : Val s b (right.at' r))
    (tops : List (Node × Node)) (ds : List Nat) (hk : 3 ≤ k)
    (ask : IsAsk ((ftsCtx pos tops ds).ask k idx 0) (T.hdJ i) T.x2) :
    Amt signImage s (askP (ftsCtx pos tops ds) k idx left right (l,r)) 55 fun t e _ m =>
      m = 1 ∧ PlainOut T s t e.v ∧ e.mid = 0 ∧ e.li = l ∧ e.ri = r := by
  have body := upperHash ht E pc flag hi nd atN ha hb ba bb hx hy ask
  have plain : ∀ a, (ftsCtx pos tops ds).finish k idx a = pure (merkleNodeOf a,0) := by
    obtain ⟨k',rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]; intro a; rfl
  simp only [askP,plain,pure_bind]
  refine Amt.bind body le_rfl ?_
  rintro t y _ _ _ ⟨rfl,h⟩
  exact Amt.pure ⟨rfl,h,rfl,rfl,rfl⟩

end GuardHigh

section HybridCold

open HybridSafe SgVm VmSafe SgNat SgNatWrap
open ShrincsGolfCandidate.S2795.Machine.Specs

variable {rb : Word} {g : Param} {i j pos a b n d l r tips eb h : Nat} {s t u : MachineState}
  {T : Tab} {x y : Node} {ra : Word} {e : PEnt} {st nonce : Nat} {ans : BitVec 256}

private theorem avSafe_lo {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ VM_LO) :
    safeAccessValid (W n) 8 = true :=
  avSafe h8 (by unfold VM_LO at hn; omega) (Or.inl hn)

private theorem safeWord_of {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ MEMORY_BYTES)
    (hs : n + 8 ≤ VM_LO ∨ VM_HI ≤ n) : SafeWord (W n) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  rw [SafeWord, bv_ofNat_toNat_of_lt (by omega)]
  omega

/-! ### Cold `Pick` (`0x150c#64` / `0x48f0#64` -> `ad SG_PC_ms_search 102`) -/

theorem pickStart_48f0_cold (pc : s.pc = 0x48f0#64) (flag : s.getReg .x23 = 127#64)
    (x8 : s.getReg .x8 = W i) (x20 : s.getReg .x20 = W tips) (hi : i < 512) (ht : tips ≤ 256) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if i < tips / 2 then 0x4940#64 else 0x48fc#64) ∧
      RegsPreserved [.x5] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have b := symRun_cold_sound pickFlag (CodeAt.sub codeAt_SG_ms_f 108 1 (by decide)) s pc trivial
  let v := pickFlag.res.toState s
  have p : v.pc = 0x48f4#64 := by
    simp only [v, Result.toState_pc, pickFlag.res, E.eval, CmpOp.eval, flag]; rfl
  have c := symRun_cold_sound pickDepth (CodeAt.sub codeAt_SG_ms_f 109 2 (by decide)) v p trivial
  refine ⟨_, b.trans c, ?_, ?_, fun _ => rfl⟩
  · have vx : v.getReg .x8 = W i := x8
    have vy : v.getReg .x20 = W tips := x20
    simp only [Result.toState_pc, pickDepth.res, E.eval, BinOp.eval, CmpOp.eval, vx, vy,
      BitVec.ult, BitVec.toNat_ushiftRight, BitVec.reduceToNat, Nat.reduceMod,
      Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (show i < 2 ^ 64 by omega),
      bv_ofNat_toNat_of_lt (show tips < 2 ^ 64 by omega), decide_eq_true_eq]
  · intro r hr; cases r <;> first | rfl | simp at hr

theorem pickStart_cold (pc : s.pc = ad SG_PC_ms_search 101) (flag : s.getReg .x23 = 127#64)
    (x8 : s.getReg .x8 = W i) (x20 : s.getReg .x20 = W tips) (hi : i < 512) (ht : tips ≤ 256) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = (if i < tips / 2 then 0x4940#64 else 0x48fc#64) ∧
      RegsPreserved [.x5] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have a := symRun_cold_sound pickJump (CodeAt.sub codeAt_SG_ms_search 101 1 (by decide)) s pc trivial
  obtain ⟨t, bc, pt, rt, mt⟩ := pickStart_48f0_cold (s := pickJump.res.toState s) rfl flag x8 x20 hi ht
  exact ⟨t, a.trans bc, pt, fun reg hreg => (rt reg hreg).trans (by cases reg <;> rfl), mt⟩

theorem pickStore_cold (pc : s.pc = 0x48fc#64) (hi : i < 512) (hj : j < 32)
    (ha : h % 8 = 0) (hh : h + 24 ≤ 0x640000)
    (x7 : s.getReg .x7 = W j) (x8 : s.getReg .x8 = W i) (x31 : s.getReg .x31 = W h)
    (en : Entry s eb i j e) :
    ∃ t, ColdSteps s 17 17 t ∧ t.pc = ad SG_PC_ms_search 102 ∧ RegsPreserved pickRegs s t ∧
      t.getMem (W (h + 16)) = W (nodeHiBit e.v) ∧
      NodeAt t (W (opening i)) e.mid ∧
      MemEqOutside [(h + 16, h + 24), (opening i, opening i + 24)] s t := by
  obtain ⟨al, lo, up, bound⟩ := slot_room hi hj
  have ha0 : (s.getReg .x8 <<< 10) + 0x640000#64 + (s.getReg .x7 <<< 5) = W (slot i j) := by
    rw [x8, x7, scale, scale, ad8, ad8]; apply congrArg (BitVec.ofNat 64); unfold slot; omega
  have hb0 : (s.getReg .x8 <<< 5) + 0x730000#64 = W (opening i) := by
    rw [x8, scale, ad8]; apply congrArg (BitVec.ofNat 64); unfold opening; omega
  have hb8 : (s.getReg .x8 <<< 5) + 0x730008#64 = W (opening i + 8) := by
    rw [x8, scale, ad8]; apply congrArg (BitVec.ofNat 64); unfold opening; omega
  have hb16 : (s.getReg .x8 <<< 5) + 0x730010#64 = W (opening i + 16) := by
    rw [x8, scale, ad8]; apply congrArg (BitVec.ofNat 64); unfold opening; omega
  have oa : opening i % 8 = 0 := by unfold opening; omega
  have ol : 0x730000 ≤ opening i := by unfold opening; omega
  change opening i + 32 ≤ 0x740000 at bound
  have hst := symRun_cold_sound pickCopy (CodeAt.sub codeAt_SG_ms_f 111 17 (by decide)) s pc (by
    simp only [Result.obligsSafe, pickCopy.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      BinOp.eval, BitVec.reduceToNat, Nat.reduceMod, ha0, hb0, hb8, hb16, x31, BitVec.add_zero, ad8]
    repeat' apply And.intro
    all_goals first
      | exact avSafe_lo (by omega) (by unfold VM_LO; omega)
      | exact ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega))
  let t := pickCopy.res.toState s
  have mem : ∀ p, t.getMem p =
      if p = W (opening i + 16) then s.getMem (W (slot i j + 16))
      else if p = W (opening i + 8) then s.getMem (W (slot i j + 8))
      else if p = W (opening i) then s.getMem (W (slot i j))
      else if p = W (h + 16) then s.getMem (W (slot i j + 24))
      else s.getMem p := fun p => by
    simp only [t, Result.toState_getMem, pickCopy.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, ha0, hb0, hb8, hb16, x31, ad8]
  refine ⟨t, hst, rfl, SymState.regsPreserved rfl s _, ?_, picked en ?_, ?_⟩
  · rw [mem, if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)),
      if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)),
      if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)),
      if_pos rfl, en.bit]
  · intro off ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    change t.getMem (W (opening i) + off) = _
    have hn1 : W (opening i) ≠ W (opening i + 16) :=
      ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    have hn2 : W (opening i + 8) ≠ W (opening i + 16) :=
      ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    have hn3 : W (opening i) ≠ W (opening i + 8) :=
      ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega)
    rcases ho with rfl | rfl | rfl <;> rw [mem] <;> simp only [BitVec.add_zero, ad8, hn1, hn2, hn3, if_false, if_true]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp
    rw [mem]
    split_ifs <;> first | rfl | (subst p; rw [tn (by unfold MEMORY_BYTES; omega)] at hp; omega)

theorem pickRun_48f0_cold (pc : s.pc = 0x48f0#64) (flag : s.getReg .x23 = 127#64)
    (hi : i < 512) (ht : tips ≤ 256) (ha : h % 8 = 0) (hh : h + 24 ≤ 0x640000)
    (x7 : s.getReg .x7 = W j) (x8 : s.getReg .x8 = W i)
    (x20 : s.getReg .x20 = W tips) (x31 : s.getReg .x31 = W h)
    (en : tips / 2 ≤ i → j < 32 ∧ Entry s eb i j e) :
    ∃ t, ColdSteps s (if i < tips / 2 then 5 else 20) (if i < tips / 2 then 5 else 20) t ∧
      t.pc = ad SG_PC_ms_search 102 ∧ RegsPreserved pickRegs s t ∧
      t.getMem (W (h + 16)) = (if i < tips / 2 then 0#64 else W (nodeHiBit e.v)) ∧
      (tips / 2 ≤ i → NodeAt t (W (opening i)) e.mid) ∧
      MemEqOutside [(h + 16, h + 24), (opening i, opening i + 24)] s t := by
  obtain ⟨u, su, pu, ru, mu⟩ := pickStart_48f0_cold pc flag x8 x20 hi ht
  have u31 := (ru _ (by decide)).trans x31
  split_ifs at pu ⊢ with low
  · have hst := symRun_cold_sound pickClear (CodeAt.sub codeAt_SG_ms_f 128 2 (by decide)) u pu (by
      simp only [Result.obligsSafe, pickClear.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u31, ad8]
      exact avSafe_lo (by omega) (by unfold VM_LO; omega))
    have mem : ∀ p, (pickClear.res.toState u).getMem p = if p = W (h + 16) then 0#64 else s.getMem p := fun p => by
      simp only [Result.toState_getMem, pickClear.res, memEval, Addr.eval, E.eval, u31, ad8, mu]
    refine ⟨_, su.trans hst, rfl,
      ru.trans (c₂ := []) (SymState.regsPreserved (st := pickClear.res.st) rfl u _) (by decide) (by decide),
      by rw [mem, if_pos rfl], fun hge => by omega, ?_⟩
    intro p hp
    have := hp (h + 16, h + 24) (by simp)
    rw [mem, if_neg]
    intro eq; rw [eq, tn (by unfold MEMORY_BYTES; omega)] at this; omega
  · obtain ⟨hj, entry⟩ := en (by omega)
    have eu : Entry u eb i j e :=
      ⟨(mu _).trans entry.low, (mu _).trans entry.high, (mu _).trans entry.bit,
       (mu _).trans entry.mid.1, (mu _).trans entry.mid.2.1, (mu _).trans entry.mid.2.2⟩
    obtain ⟨t, run, pt, rt, bit, nd, frame⟩ := pickStore_cold pu hi hj ha hh
      ((ru _ (by decide)).trans x7) ((ru _ (by decide)).trans x8) u31 eu
    exact ⟨t, su.trans run, pt, ru.trans rt (by decide) (fun _ h => h), bit, fun _ => nd,
      fun p hp => (frame p hp).trans (mu p)⟩

theorem pickRun_cold (pc : s.pc = ad SG_PC_ms_search 101) (flag : s.getReg .x23 = 127#64)
    (hi : i < 512) (ht : tips ≤ 256) (ha : h % 8 = 0) (hh : h + 24 ≤ 0x640000)
    (x7 : s.getReg .x7 = W j) (x8 : s.getReg .x8 = W i)
    (x20 : s.getReg .x20 = W tips) (x31 : s.getReg .x31 = W h)
    (en : tips / 2 ≤ i → j < 32 ∧ Entry s eb i j e) :
    ∃ t, ColdSteps s (if i < tips / 2 then 6 else 21) (if i < tips / 2 then 6 else 21) t ∧
      t.pc = ad SG_PC_ms_search 102 ∧ RegsPreserved pickRegs s t ∧
      t.getMem (W (h + 16)) = (if i < tips / 2 then 0#64 else W (nodeHiBit e.v)) ∧
      (tips / 2 ≤ i → NodeAt t (W (opening i)) e.mid) ∧
      MemEqOutside [(h + 16, h + 24), (opening i, opening i + 24)] s t := by
  have a := symRun_cold_sound pickJump (CodeAt.sub codeAt_SG_ms_search 101 1 (by decide)) s pc trivial
  let s1 := pickJump.res.toState s
  have en1 : tips / 2 ≤ i → j < 32 ∧ Entry s1 eb i j e := fun hge =>
    let ⟨hj, he⟩ := en hge
    ⟨hj, ⟨he.low, he.high, he.bit, he.mid.1, he.mid.2.1, he.mid.2.2⟩⟩
  obtain ⟨t, run, pt, rt, bit, nd, frame⟩ :=
    pickRun_48f0_cold (s := s1) rfl flag hi ht ha hh x7 x8 x20 x31 en1
  refine ⟨t, ?_, pt, fun reg hreg => (rt reg hreg).trans (by cases reg <;> rfl), bit, nd, frame⟩
  split_ifs at run ⊢ <;> exact a.trans run

/-! ### Cold + Hybrid `ChainRun` (`HybRunAt rb`) -/

theorem storeC_cold (pc : s.pc = 0x4870#64) (ptr : s.getReg .x15 = W g.p)
    (l : s.getReg .x10 = nodeLo0 x) (h : s.getReg .x11 = nodeLo1 x)
    (b : s.getReg .x12 = W (nodeHiBit x)) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = 0x487c#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(g.p, g.p + 32)] s t ∧ NodeAt t (W g.p) x := by
  have al := g.al
  have hi := g.hi
  have run := symRun_cold_sound saveC (CodeAt.sub codeAt_SG_ms_f 76 3 (by decide)) s pc (by
    simp only [Result.obligsSafe, saveC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      ptr, W, ad8, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact avSafe_lo (by omega) (by unfold VM_LO; omega))
  let t := saveC.res.toState s
  have mem : ∀ p, t.getMem p =
      if p = W (g.p + 16) then W (nodeHiBit x) else if p = W (g.p + 8) then nodeLo1 x
      else if p = W g.p then nodeLo0 x else s.getMem p := fun p => by
    simp only [t, Result.toState_getMem, saveC.res, memEval, Addr.eval, E.eval, ptr, W, ad8, BitVec.add_zero, l, h, b]
  refine ⟨t, run, rfl, fun r => by cases r <;> rfl, ?_, ?_⟩
  · intro p hp
    have := hp _ (List.mem_singleton_self _)
    rw [mem]; split_ifs <;> first | rfl | (subst p; rw [tn (by unfold MEMORY_BYTES; omega)] at this; omega)
  · unfold NodeAt
    rw [mem, mem, mem, show W g.p + 8#64 = W (g.p + 8) from ad8 _ 8, show W g.p + 16#64 = W (g.p + 16) from ad8 _ 16]
    simp only [W, if_true]
    repeat' apply And.intro
    all_goals repeat' rw [if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega))]
    all_goals trivial

theorem reduceRun_cold (pc : s.pc = 0x4864#64) (args : Args g st n s) (hn : n < 128) (out : Answer s ans) :
    ∃ t k cyc, k ≤ 18 ∧ cyc ≤ 21 ∧ ColdSteps s k cyc t ∧ Live g st n t (chainNodeOf ans) ∧
      Frame g.p s t ∧ (n ≠ g.e → ∀ p, t.getMem p = s.getMem p) := by
  have pre := symRun_cold_sound reduceC (CodeAt.sub codeAt_SG_ms_f 73 2 (by decide)) s pc trivial
  let v := reduceC.res.toState s
  obtain ⟨w, run, pw, l, h, b, r, m⟩ :=
    houtNodeC1_cold v rfl ans HI_A (by decide) (by decide) rfl out.w0 out.w1 out.w2
  have p : w.pc = 0x486c#64 := by rw [pw]; change 0x486c#64 &&& ~~~1#64 = _; decide
  have test := symRun_cold_sound testC (CodeAt.sub codeAt_SG_ms_f 75 1 (by decide)) w p trivial
  let u := testC.res.toState w
  have ru : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] s u := by
    intro q hq
    have eq := r q (fun z => hq ((by decide : ∀ q ∈ houtNodeC1Clob, q ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13]) q z))
    cases q <;> first | exact eq | simp at hq
  have mu : ∀ p, u.getMem p = s.getMem p := m
  have au := args.keep ru (fun p _ => mu p)
  have pu : u.pc = if n = g.e then 0x4870#64 else 0x487c#64 := by
    have eq : (w.getReg .x16 = w.getReg .x17) ↔ n = g.e := by
      change (u.getReg .x16 = u.getReg .x17) ↔ _
      rw [au.h16, au.h17]
      exact ⟨fun z => by
        have hv := congrArg BitVec.toNat z
        rw [tn (by unfold MEMORY_BYTES; omega), tn (by have := g.small; unfold MEMORY_BYTES; omega)] at hv
        exact hv, fun z => by rw [z]⟩
    simp [u, testC.res, E.eval, CmpOp.eval, eq]
  have z : ColdSteps s 15 18 u := (pre.trans run).trans test
  by_cases eq : n = g.e
  · obtain ⟨t, run', pt, rt, mt, mid⟩ :=
      storeC_cold (g := g) (x := chainNodeOf ans) (pu.trans (if_pos eq)) au.h15 l h b
    have at' := au.keep (t := t) (fun q _ => rt q) (fun q hq => mt q (by
      intro b hb; rw [List.mem_singleton.mp hb]; exact Or.inl (hq.trans_le g.lo)))
    refine ⟨t, 18, 21, le_rfl, le_rfl, z.trans run',
      ⟨at', pt, (rt _).trans l, (rt _).trans h, (rt _).trans b, fun _ => mid⟩,
      ⟨fun q hq => (rt q).trans (ru.mono (by decide : ∀ r ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13], r ∈ gRegs) q hq), ?_⟩,
      fun ne => absurd eq ne⟩
    intro q hq
    exact (mt q fun b hb => hq b (List.mem_cons_of_mem _ hb)).trans (mu q)
  · exact ⟨u, 15, 18, by decide, by decide, z, ⟨au, pu.trans (if_neg eq), l, h, b, fun he => absurd he eq⟩,
      ⟨ru.mono (by decide), fun q _ => mu q⟩, fun _ => mu⟩

theorem stepInput_cold (live : Live g st (n + 1) s x) (hn : n + 1 < 128) :
    ∃ t, ColdSteps s 11 11 t ∧ t.pc = 0x48a8#64 ∧ t.getReg .x5 = 0#64 ∧
      hashArgumentsValid t = true ∧ SafeHash t ∧
      hashInput t = wireBgsGuard g.pos 0 g.ow g.d g.idx st x ∧
      t.getReg .x12 = ADDR_HOUT ∧ Args g st (n + 1) t ∧
      RegsPreserved gRegs s t ∧ MemEqOutside [gBuf] s t := by
  have branch := symRun_cold_sound doneC (CodeAt.sub codeAt_SG_ms_f 79 1 (by decide)) s live.pc trivial
  let v := doneC.res.toState s
  have nz : s.getReg .x16 ≠ 0#64 := by
    rw [live.h16]; exact ne' (by unfold MEMORY_BYTES; omega) (by decide) (by omega)
  have pv : v.pc = 0x4880#64 := by simp [v, doneC.res, E.eval, CmpOp.eval, nz]
  have pre := symRun_cold_sound inputC (CodeAt.sub codeAt_SG_ms_f 80 10 (by decide)) v pv (by
    simp [Result.obligsSafe, inputC.res, Oblig.allSafe])
  let t := inputC.res.toState v
  have tv : t.getReg .x10 = ADDR_HBUF := rfl
  have tl : t.getReg .x11 = 64#64 := rfl
  have td : t.getReg .x12 = ADDR_HOUT := rfl
  have hsafe : SafeHash t := by
    unfold SafeHash; rw [tv, tl, td]; exact ⟨Or.inl (by decide), Or.inl (by decide)⟩
  have mem : ∀ p, t.getMem p =
      if p = 0x1018#64 then nodeLo1 x else if p = 0x1010#64 then nodeLo0 x
      else if p = 0x1000#64 then (W (nodeHiBit x) <<< 40) ||| hdr g st else s.getMem p := fun p => by
    simp only [t, v, Result.toState_getMem, Result.toState_getReg, inputC.res, doneC.res, RegFile.get,
      memEval, Addr.eval, E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod, live.low, live.high, live.bit, live.h14]
  refine ⟨t, branch.trans pre, rfl, rfl,
    hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 tv tl rfl le_rfl (by decide) (by decide) (by decide) (by decide),
    hsafe, guardQuery live tv tl mem, td, ?_, ?_, ?_⟩
  · exact ⟨live.h14, live.h15, live.h16, live.h17, by rw [mem]; exact live.word,
      by rw [mem]; exact live.p4, by rw [mem]; exact live.p5, by rw [mem]; exact live.p6, by rw [mem]; exact live.p7⟩
  · intro r hr; cases r <;> first | rfl | simp [gRegs] at hr
  · intro p hp
    have := hp gBuf (by simp)
    rw [mem]; split_ifs <;> first | rfl | (subst p; exfalso; revert this; decide)

theorem advance_cold (pc : t.pc = 0x48a8#64) (dest : t.getReg .x12 = ADDR_HOUT)
    (args : Args g st (n + 1) t) (h : st + 1 < 128) (ans : BitVec 256) :
    ∃ v, ColdSteps (writeHash t ans) 5 5 v ∧ v.pc = 0x4864#64 ∧
      Args g (st + 1) n v ∧ Answer v ans ∧ RegsPreserved gRegs t v ∧ MemEqOutside [gBuf] t v := by
  have p : (writeHash t ans).pc = 0x48ac#64 := by rw [writeHash_pc, pc]; rfl
  have run := symRun_cold_sound backC (CodeAt.sub codeAt_SG_ms_f 91 5 (by decide)) _ p trivial
  let v := backC.res.toState (writeHash t ans)
  have hk : ∀ p : Word, p.toNat < 0x1040 ∨ 0x1060 ≤ p.toNat → v.getMem p = t.getMem p := fun p hp => by
    change (writeHash t ans).getMem p = _
    apply writeHash_getMem_ne
    all_goals rw [dest]; intro eq; have := congrArg BitVec.toNat eq; simp [ADDR_HOUT] at this; omega
  have out := writeHash_getMem_words t ans
  rw [dest] at out
  refine ⟨v, run, rfl, ⟨?_, ?_, ?_, ?_, (hk _ (by decide)).trans args.word, (hk _ (by decide)).trans args.p4,
    (hk _ (by decide)).trans args.p5, (hk _ (by decide)).trans args.p6, (hk _ (by decide)).trans args.p7⟩,
    ⟨out.1, out.2.1, out.2.2.1⟩, ?_, ?_⟩
  · simp only [v, Result.toState_getReg, backC.res, RegFile.get, E.eval, BinOp.eval, writeHash_getReg, args.h14]
    exact packHdr0_add_step _ _ _ _ _ h
  · exact (writeHash_getReg t ans _).trans args.h15
  · simp only [v, Result.toState_getReg, backC.res, RegFile.get, E.eval, BinOp.eval, writeHash_getReg, args.h16]
    exact dec1 n
  · exact (writeHash_getReg t ans _).trans args.h17
  · intro r hr
    exact (SymState.regsPreserved (st := backC.res.st) (clob := gRegs) rfl (writeHash t ans) _ r hr).trans (writeHash_getReg t ans r)
  · intro p hp
    have := hp gBuf (by simp)
    exact hk p (by unfold gBuf at this; dsimp only at this; omega)

theorem oneGuard_hyb_at (hrb : validRegBase rb) (live : Live g st (n + 1) s x) (h : st + n + 1 < 128) :
    HybRunAt rb s (hQuery (wireBgsGuard g.pos 0 g.ow g.d g.idx st x)) 738 (fun u ans c =>
      c.cycles ≤ 740 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1 ∧
      Live g (st + 1) n u (chainNodeOf ans) ∧ Frame g.p s u ∧
      (n ≠ g.e → MemEqOutside [gBuf] s u)) := by
  obtain ⟨t, z, p, h5, hv, hsafe, hq, d, args, rt, mt⟩ := stepInput_cold live (by omega)
  have hf : fetch signImage t = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_SG_ms_f 90 0x00000073#32 rfl t p).trans decode_ecall
  have hcold : ColdPC t.pc := by rw [p]; exact coldRangeBool_spec (pc := 0x48a8#64) (n := 1) (by decide) 0 (by decide)
  have hhash := HybRunAt.of_hash hrb hf h5 hv hsafe hcold hq
  have h1 := (HybRunAt.steps_then hrb z hhash).then_steps_var (M := 23) hrb
    (Q := fun u ans c => c.cycles ≤ 740 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1 ∧
      Live g (st + 1) n u (chainNodeOf ans) ∧ Frame g.p s u ∧ (n ≠ g.e → MemEqOutside [gBuf] s u))
    fun g1 ans c ⟨c0, c', _, hc0c, hc0b, hc0ca, ⟨hg1, hc'st, hc'cy, hc'b, hc'ca⟩, _, hceq⟩ _ => by
      subst hg1
      obtain ⟨v, y, p', args', hv', rv, mv⟩ := advance_cold p d args (by omega) ans
      obtain ⟨u, k, cyc, hk, hcyc, y', live', fr, mu⟩ := reduceRun_cold p' args' (by omega) hv'
      have hr := rt.trans rv (fun _ z => z) (fun _ z => z) (c := gRegs)
      have hm := mt.trans mv
      have hbl1 : (wireBgsGuard g.pos 0 g.ow g.d g.idx st x).blocks = 1 := rfl
      rw [hbl1] at hc'cy hc'b
      refine ⟨5 + k, 5 + cyc, u, by omega, y.trans y', fun hks hcs hkle hcle => ?_⟩
      refine ⟨?_, ?_, ?_, live', (Frame.ofBuf hr hm).trans fr, fun ne q hq' => (mu ne q).trans (hm q hq')⟩
      · simp only [ExecCost.add, hceq] at *; omega
      · simp only [ExecCost.add, hceq, hc0b, hc'b]
      · simp only [ExecCost.add, hceq, hc0ca, hc'ca]
  exact h1.conseq (by decide) fun _ _ _ x _ => x

theorem segment_hyb_at (hrb : validRegBase rb) (len : Nat) (live : Live g st (len + n) s x)
    (h : st + len + n < 128) :
    HybRunAt rb s (ftsChainM g.pos 0 g.ow g.d g.idx st len x) (738 * len) (fun t y c =>
      c.cycles ≤ 740 * len + len * ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = len ∧ c.calls = len ∧
      Live g (st + len) n t y ∧ Frame g.p s t ∧
      (len + n ≤ g.e → MemEqOutside [gBuf] s t)) := by
  induction len generalizing st s x with
  | zero =>
    rw [ftsChainM]; rw [Nat.zero_add] at live
    refine (HybRunAt.ret x).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨by simp, rfl, rfl, live, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  | succ len ih =>
    rw [ftsChainM]
    rw [show len + 1 + n = len + n + 1 by omega] at live
    refine ((oneGuard_hyb_at hrb live (by omega)).bind_flat (m₂ := 738 * len)
      fun u ans c₁ ⟨hc1, hb1, hca1, L, F, M⟩ _ => ?_).conseq (by omega) (fun _ _ _ x _ => x)
    refine (ih (st := st + 1) L (by omega)).conseq le_rfl fun t y c₂ ⟨hc2, hb2, hca2, L', F', M'⟩ _ => ?_
    rw [show st + len.succ = st + 1 + len by omega]
    refine ⟨?_, ?_, ?_, L', F.trans F', fun le => (M (by omega)).trans (M' (by omega))⟩
    · simp only [ExecCost.add]
      have h740 : 740 * (len + 1) = 740 + 740 * len := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have hoq : (len + 1) * ORACLE_QUERY_RISCV_CYCLES = ORACLE_QUERY_RISCV_CYCLES + len * ORACLE_QUERY_RISCV_CYCLES := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    · simp only [ExecCost.add, hb1, hb2]; omega
    · simp only [ExecCost.add, hca1, hca2]; omega

theorem both_hyb_at (hrb : validRegBase rb) (live : Live g 0 (cap 0 g.d) s x)
    (he : g.e ≤ cap 0 g.d) (h : cap 0 g.d < 128) :
    HybRunAt rb s (ftsChainSaveM g.pos 0 g.ow g.d g.idx g.e x) (738 * cap 0 g.d) (fun t y c =>
      c.cycles ≤ 740 * cap 0 g.d + cap 0 g.d * ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = cap 0 g.d ∧ c.calls = cap 0 g.d ∧
      Live g (cap 0 g.d) 0 t y.1 ∧ Frame g.p s t ∧ NodeAt t (W g.p) y.2) := by
  unfold ftsChainSaveM
  have first := segment_hyb_at hrb (n := g.e) (cap 0 g.d - g.e) (st := 0) (s := s) (x := x)
    (by rw [Nat.sub_add_cancel he]; exact live) (by omega)
  refine (first.bind_flat (m₂ := 738 * g.e) fun u mid c₁ ⟨hc1, hb1, hca1, L, F, _⟩ _ => ?_).conseq
    (by rw [← Nat.mul_add, Nat.sub_add_cancel he]) (fun _ _ _ x _ => x)
  rw [Nat.zero_add] at L
  refine ((segment_hyb_at hrb (n := 0) g.e L (by omega)).bind_flat (m₂ := 0)
    fun t y1 c₂ ⟨hc2, hb2, hca2, L', F', M'⟩ _ => (HybRunAt.ret (y1, mid)).conseq le_rfl fun _ _ c₃ ⟨hteq, hyeq, hc3⟩ _ => by
      subst hteq; subst hyeq; subst hc3
      rw [show (cap 0 g.d - g.e) + g.e = cap 0 g.d by omega] at L'
      refine ⟨?_, ?_, ?_, L', F.trans F', keepMid (g := g) (M' le_rfl) (L.mid rfl)⟩
      · simp only [ExecCost.add]
        have h1 : 740 * (cap 0 g.d - g.e) + 740 * g.e = 740 * cap 0 g.d := by rw [← Nat.mul_add, Nat.sub_add_cancel he]
        have h2 : (cap 0 g.d - g.e) * ORACLE_QUERY_RISCV_CYCLES + g.e * ORACLE_QUERY_RISCV_CYCLES =
            cap 0 g.d * ORACLE_QUERY_RISCV_CYCLES := by rw [← Nat.add_mul, Nat.sub_add_cancel he]
        omega
      · simp only [ExecCost.add, hb1, hb2]; omega
      · simp only [ExecCost.add, hca1, hca2]; omega).conseq (by omega) (fun _ _ _ x _ => x)

theorem leave_cold (ht : TabOK T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (live : Live g st 0 s x) {mid : Node} (hm : NodeAt s (W g.p) mid)
    (sp : s.getReg .x2 = W T.F) (save : s.getMem (W (T.F + 120)) = ra) :
    ∃ t, ColdSteps s 5 5 t ∧ Returned g ra t x mid ∧ Frame g.p s t := by
  have branch := symRun_cold_sound doneC (CodeAt.sub codeAt_SG_ms_f 79 1 (by decide)) s live.pc trivial
  let v := doneC.res.toState s
  have pv : v.pc = 0x48c0#64 := by simp [v, doneC.res, E.eval, CmpOp.eval, live.h16, W]
  obtain ⟨al, lo, hi⟩ := ht.F
  have pa := g.al
  have ph := g.hi
  have ll : 0x730000 ≤ srTabHi := by decide
  have v2 : v.getReg .x2 = W T.F := sp
  have vp : v.getReg .x15 = W g.p := live.h15
  have run := symRun_cold_sound exitC (CodeAt.sub codeAt_SG_ms_f 96 4 (by decide)) v pv (by
    simp only [Result.obligsSafe, exitC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, v2, vp, W, ad8]
    repeat' apply And.intro
    all_goals first
      | exact avSafe (by omega) (by unfold MEMORY_BYTES at *; omega) (by omega)
      | exact avSafe_lo (by omega) (by unfold VM_LO; omega)
      | exact ne' (by unfold MEMORY_BYTES at *; omega) (by unfold MEMORY_BYTES at *; omega) (by omega))
  let t := exitC.res.toState v
  have mem : ∀ p, t.getMem p = if p = W (g.p + 24) then W (nodeHiBit x) else s.getMem p := fun p => by
    have vx : v.getReg .x12 = W (nodeHiBit x) := live.bit
    simp only [t, Result.toState_getMem, exitC.res, memEval, Addr.eval, E.eval, vp, W, ad8, vx]; rfl
  have link : t.getReg .x1 = ra := by
    simp only [t, Result.toState_getReg, exitC.res, RegFile.get, E.eval, BinOp.eval, v2, W, ad8]
    exact save
  refine ⟨t, branch.trans run, ⟨?_, link, live.low, live.high, rfl, by rw [mem, if_pos rfl], ?_⟩, ?_, ?_⟩
  · rw [← link]; rfl
  · unfold NodeAt at hm ⊢
    rw [mem, mem, mem, show W g.p + 8#64 = W (g.p + 8) from ad8 _ 8, show W g.p + 16#64 = W (g.p + 16) from ad8 _ 16]
    repeat' rw [if_neg (ne' (by unfold MEMORY_BYTES; omega) (by unfold MEMORY_BYTES; omega) (by omega))]
    rw [show W g.p + 8#64 = W (g.p + 8) from ad8 _ 8, show W g.p + 16#64 = W (g.p + 16) from ad8 _ 16] at hm
    exact hm
  · intro r hr; cases r <;> first | rfl | simp [gRegs] at hr
  · intro p hp
    have := hp (g.p, g.p + 32) (by simp [gArea])
    rw [mem, if_neg]
    intro eq; rw [eq, tn (by unfold MEMORY_BYTES; omega)] at this; omega

theorem guardRun_hyb_at (hrb : validRegBase rb) (ht : TabOK T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (pc : s.pc = 0x4864#64) (args : Args g 0 (cap 0 g.d) s)
    (out : Answer s ans) (sp : s.getReg .x2 = W T.F) (save : s.getMem (W (T.F + 120)) = ra)
    (he : g.e ≤ cap 0 g.d) (h : cap 0 g.d < 128) :
    HybRunAt rb s (ftsChainSaveM g.pos 0 g.ow g.d g.idx g.e (chainNodeOf ans)) (483 + 738 * cap 0 g.d)
      (fun t y c =>
        c.cycles ≤ 486 + 740 * cap 0 g.d + cap 0 g.d * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = cap 0 g.d ∧ c.calls = cap 0 g.d ∧
        Returned g ra t y.1 y.2 ∧ Frame g.p s t) := by
  obtain ⟨u, k, cyc, hk, hcyc, z, L, F, _⟩ := reduceRun_cold pc args h out
  have hbody := (HybRunAt.steps_then hrb z (both_hyb_at hrb L he h)).then_steps_var (M := 5) hrb
    (Q := fun t y c => c.cycles ≤ 486 + 740 * cap 0 g.d + cap 0 g.d * ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = cap 0 g.d ∧ c.calls = cap 0 g.d ∧ Returned g ra t y.1 y.2 ∧ Frame g.p s t)
    fun v y c ⟨c0, c', _, hc0c, hc0b, hc0ca, ⟨hc', hb', hca', L', F', hm⟩, _, hceq⟩ _ => by
      have f := F.trans F'
      obtain ⟨t, z', ret, last⟩ := leave_cold ht hF_safe L' hm ((f.regs _ (by decide)).trans sp) (f.save ht save)
      refine ⟨5, 5, t, le_rfl, z', fun _ hcs _ hcle => ?_⟩
      refine ⟨?_, ?_, ?_, ret, f.trans last⟩
      · simp only [ExecCost.add, hceq] at *; omega
      · simp only [ExecCost.add, hceq, hc0b, hb'] at *; omega
      · simp only [ExecCost.add, hceq, hc0ca, hca'] at *; omega
  exact hbody.conseq (by omega) fun _ _ _ x _ => x

/-! ### Cold + Hybrid `GuardMerge` (`HybRunAt rb`) -/

theorem headRun_cold (loc : Location g i j) (pc : s.pc = retPC g.d)
    (x8 : s.getReg .x8 = W i) (x25 : s.getReg .x25 = W j)
    (digit : s.getMem (ShrincsGolfCandidate.S2769.Machine.ubA (152 + 8 * g.d)) = W g.e) :
    ∃ t k, k ≤ 8 ∧ ColdSteps s k k t ∧ Ready g i j t ∧
      RegsPreserved gRegs s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have dep := loc.depth
  have idx := loc.index
  rcases (show g.d = 0 ∨ g.d = 1 by omega) with d | d
  · rw [d] at pc idx digit
    have run := symRun_cold_sound halfC (CodeAt.sub codeAt_SG_ms_f 59 5 (by decide)) s pc (by
      simp [Result.obligsSafe, halfC.res, Oblig.allSafe])
    refine ⟨_, 5, by decide, run, ⟨rfl, x8, ?_, by rw [d]; rfl, digit, x25⟩,
      SymState.regsPreserved rfl _ _, fun _ => rfl⟩
    simp only [Result.toState_getReg, halfC.res, RegFile.get, E.eval, BinOp.eval, x8, and1, hdr, idx, d]
    change (W (i % 2) <<< 16) + 768#64 = packHdr0 0 KIND_BGS_GUARD 0 (i % 2) 0 0 0
    generalize h : i % 2 = r'
    rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> decide
  · rw [d] at pc idx digit
    have run := symRun_cold_sound quarterC (CodeAt.sub codeAt_SG_ms_f 21 8 (by decide)) s pc (by
      simp [Result.obligsSafe, quarterC.res, Oblig.allSafe])
    refine ⟨_, 8, le_rfl, run, ⟨rfl, x8, ?_, by rw [d]; rfl, digit, x25⟩,
      SymState.regsPreserved rfl _ _, fun _ => rfl⟩
    simp only [Result.toState_getReg, quarterC.res, RegFile.get, E.eval, BinOp.eval, x8, and3, hdr, idx, d]
    change ((W (i % 4) <<< 16) ||| 0x10000000#64) + 768#64 = packHdr0 0 KIND_BGS_GUARD 0 (i % 4) 1 0 0
    generalize h : i % 4 = r'
    rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem setupRun_cold (loc : Location g i j) (r : Ready g i j s) (raw : Raw g s ans) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = 0x4864#64 ∧ Args g 0 (cap 0 g.d) t ∧
      Answer t ans ∧ Frame g.p s t := by
  have run := symRun_cold_sound setupC (CodeAt.sub codeAt_SG_ms_f 64 9 (by decide)) s r.pc (by
    simp [Result.obligsSafe, setupC.res, Oblig.allSafe])
  let t := setupC.res.toState s
  have mem : ∀ p, t.getMem p = if p = 0x1028#64 then 0#64 else if p = 0x1020#64 then 0#64 else s.getMem p := fun p => by
    simp only [t, Result.toState_getMem, setupC.res, memEval, Addr.eval, E.eval]; rfl
  refine ⟨t, run, rfl, ⟨r.h14, ?_, r.h16, r.h17, by rw [mem]; exact raw.word, by rw [mem]; rfl,
    by rw [mem]; rfl, by rw [mem]; exact raw.p6, by rw [mem]; exact raw.p7⟩,
    ⟨by rw [mem]; exact raw.w0, by rw [mem]; exact raw.w1, by rw [mem]; exact raw.w2⟩,
    SymState.regsPreserved rfl _ _, ?_⟩
  · simp only [t, Result.toState_getReg, setupC.res, RegFile.get, E.eval, BinOp.eval, r.h8, r.h25,
      BitVec.reduceToNat, Nat.reduceMod, loc.ptr]
    rw [scale, scale, ad8, ad8]; apply congrArg (BitVec.ofNat 64); unfold slot; omega
  · intro p hp
    have := hp gBuf (by simp [gArea])
    rw [mem]; split_ifs <;> first | rfl | (subst p; exfalso; revert this; decide)

private theorem hyb_hash_merge_packet_at (hrb : validRegBase rb) (s : MachineState)
    (hpc : s.pc = SG_PC_hash_merge_m) (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r) (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    HybRunAt rb s (hQuery q) 80 (fun u ans c =>
      Ret s u hashMergeMClob hashBufRange ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      (∀ k < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * k)) =
        S2769.Machine.packet kind layer word1 idx1 idx2 step l r k) ∧
      c.cycles ≤ 62 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  HybRunAt.of_nat_sim hrb (idx := 878) (npc := NAT_PC_hash_merge_m) (m := 20)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      have hrun := (hashMergePacket_emu h_nat hnpc kind layer word1 idx1 idx2 step l r
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3) ((hregs .x14 (by decide)).trans ha4)
        ((hregs .x15 (by decide)).trans ha5) ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)).toSimRun
      refine hrun.conseq (by decide) fun h_ret ans c ⟨hpc_r, h0', h8', h16', h24', hreg_p, hmem_p, _, _, _, _, hbuf, hc_eq⟩ _ => by
        have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
        obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
        have hkp := cbHostKeep_of_ret hreg_p (by decide)
        have hvm := memEqOutside_vm_safe hmem_p (by intro rng hr; simp [hashBufRange] at hr; rcases hr with rfl; left; decide)
        refine ⟨hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
          ⟨natPostGuest_ret hm0 hregs hmem hreg_p hmem_p,
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h0',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h8',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h16',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h24',
           fun k hk => (natPostGuest_getMem_safe (Or.inl (by
             have : (ADDR_HBUF + BitVec.ofNat 64 (8 * k)).toNat = 0x1000 + 8 * k := by
               simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
             unfold VM_LO; omega))).trans (hbuf k hk),
           by subst hc_eq; simp [ExecCost.add]; omega,
           by subst hc_eq; rfl, by subst hc_eq; rfl⟩⟩

theorem mergeAsk_hyb_at (hrb : validRegBase rb) (loc : Location g i j) (h : Merge g i j nonce s x y) :
    HybRunAt rb s (hQuery (mergeQ g nonce x y)) 80 (fun t ans c =>
      c.cycles ≤ 62 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1 ∧
      Raw g t ans ∧ Frame g.p s t ∧ t.pc = retPC g.d ∧
      t.getReg .x8 = W i ∧ t.getReg .x25 = W j ∧ t.getMem (digitPtr g.d) = W g.e) := by
  refine (hyb_hash_merge_packet_at hrb s h.pc KIND_BGS_NODE 0 (bgsWord1 g.pos 0 g.ow)
    g.idx (g.d + 1) nonce x y h.x10 h.x11 h.x12 h.x13 h.x14 h.x15 h.x16 h.x17).conseq le_rfl ?_
  rintro t ans c ⟨⟨pc, r, m⟩, w0, w1, w2, _, buf, hcy, hb, hca⟩ _
  refine ⟨hcy, hb, hca, ⟨⟨w0, w1, w2⟩, buf 1 (by decide), buf 6 (by decide), buf 7 (by decide)⟩,
    Frame.ofBuf (r.mono (by decide)) m, ?_, (r _ (by decide)).trans h.x8, (r _ (by decide)).trans h.x25, ?_⟩
  · rw [pc, h.link, retPC]; split <;> decide
  · refine (m _ ?_).trans h.digit
    intro b hb'
    rw [List.mem_singleton.mp hb']
    have d := loc.depth
    rcases (show g.d = 0 ∨ g.d = 1 by omega) with z | z <;> rw [z] <;> decide

theorem mergeRun_hyb_at (hrb : validRegBase rb) (ht : TabOK T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (loc : Location g i j) (h : Merge g i j nonce s x y)
    (sp : s.getReg .x2 = W T.F) (save : s.getMem (W (T.F + 120)) = ra) :
    HybRunAt rb s (guardM g nonce x y) (920 + 738 * cap 0 g.d) (fun t v c =>
      c.cycles ≤ 905 + 740 * cap 0 g.d + (1 + cap 0 g.d) * ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = 1 + cap 0 g.d ∧ c.calls = 1 + cap 0 g.d ∧
      Returned g ra t v.1 v.2 ∧ Frame g.p s t) := by
  unfold guardM
  refine ((mergeAsk_hyb_at hrb loc h).bind_flat (m₂ := 840 + 738 * cap 0 g.d)
    fun t ans c₁ ⟨hc1, hb1, hca1, raw, f, pc, x8, x25, digit⟩ _ => ?_).conseq (by omega) (fun _ _ _ x _ => x)
  obtain ⟨v, k, hk, z, r, rv, mv⟩ := headRun_cold loc pc x8 x25 digit
  have raw' : Raw g v ans := ⟨⟨(mv _).trans raw.w0, (mv _).trans raw.w1, (mv _).trans raw.w2⟩,
    (mv _).trans raw.word, (mv _).trans raw.p6, (mv _).trans raw.p7⟩
  obtain ⟨w, z', pw, args, out, fw⟩ := setupRun_cold loc r raw'
  have fr := (f.trans ⟨rv, fun p _ => mv p⟩).trans fw
  have hc : cap 0 g.d < 128 := by
    have d := loc.depth; rcases (show g.d = 0 ∨ g.d = 1 by omega) with hd | hd <;> rw [hd] <;> decide
  have body := guardRun_hyb_at hrb ht hF_safe pw args out ((fr.regs _ (by decide)).trans sp) (fr.save ht save) loc.digit hc
  refine (HybRunAt.steps_then hrb (z.trans z') body).conseq (by omega)
    fun u y c₂ ⟨c0, c', _, hc0c, hc0b, hc0ca, ⟨hc', hb', hca', ret, fr'⟩, _, hceq⟩ _ => ?_
  refine ⟨?_, ?_, ?_, ret, fr.trans fr'⟩
  · simp only [ExecCost.add, hceq] at *; rw [Nat.add_mul, Nat.one_mul]; omega
  · simp only [ExecCost.add, hceq, hb1, hc0b, hb'] at *; omega
  · simp only [ExecCost.add, hceq, hca1, hc0ca, hca'] at *; omega

/-! ### Cold + Hybrid `GuardInputs` (`quarter_spec_4740_hyb_at`, `quarter_spec_hyb_at`) -/

shrincs_block fSave0 := symRun {} (fcut 0 1) 0x4740#64 1

theorem save_f0_cold (ht : TabOK T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (pc : s.pc = 0x4740#64) (sp : s.getReg .x2 = W T.F) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = 0x4744#64 ∧ Start T s t := by
  obtain ⟨al, lo, hi⟩ := ht.F
  have run := symRun_cold_sound fSave0 (CodeAt.sub codeAt_SG_ms_f 0 1 (by decide)) s pc (by
    simp only [Result.obligsSafe, fSave0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, W, ad8]
    exact avSafe (by omega) (by unfold MEMORY_BYTES at *; omega) (by omega))
  let t := fSave0.res.toState s
  have mem : ∀ p, t.getMem p = if p = W (T.F + 120) then s.getReg .x1 else s.getMem p := fun p => by
    simp only [t, Result.toState_getMem, fSave0.res, memEval, Addr.eval, E.eval, sp, W, ad8]
  refine ⟨t, run, rfl, ⟨fun r => by cases r <;> rfl, by rw [mem, if_pos rfl], ?_⟩⟩
  intro p hp
  have := hp (stackWord T) (by simp)
  rw [mem, if_neg]
  intro eq; rw [eq, tn (by unfold MEMORY_BYTES at *; omega)] at this; unfold stackWord at this; dsimp at this; omega

theorem quarterStart_cold (ht : TabOK T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (pc : s.pc = SG_PC_ms_htip) (sp : s.getReg .x2 = W T.F) (flag : s.getReg .x23 = 127#64) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = 0x4744#64 ∧ Start T s t := by
  have z := symRun_cold_sound qBranch (CodeAt.sub codeAt_SG_ms_htip 0 1 (by decide)) s pc trivial
  have p : (qBranch.res.toState s).pc = 0x19dc#64 := by
    simp only [Result.toState_pc, qBranch.res, E.eval, CmpOp.eval, flag]; rfl
  have y := symRun_cold_sound qJump (CodeAt.sub codeAt_SG_ms_htip 13 1 (by decide)) _ p trivial
  obtain ⟨t, z', pt, start⟩ := save_f0_cold ht hF_safe (s := qJump.res.toState (qBranch.res.toState s)) rfl sp
  exact ⟨t, (z.trans y).trans z', pt, ⟨fun reg => (start.regs reg).trans (by cases reg <;> rfl), start.link, start.mem⟩⟩

theorem qRun_cold (pc : s.pc = 0x4744#64) (r : Row T i j pos 2 s)
    (hrow_safe : T.row i + 56 ≤ VM_LO ∨ VM_HI ≤ T.row i)
    (hi : T.tip0 ≤ i) (hi' : i < 512) (hj : j < 5) (hp : pos < 2 ^ 40)
    (l : NodeAt s (W (qBase (i - T.tip0))) x)
    (h : NodeAt s (W (qBase (i - T.tip0) + 32)) y)
    (d : g.d = 1) (p : g.pos = pos) (o : g.ow = (i - T.tip0) / 4) (ix : g.idx = (i - T.tip0) % 4)
    (digit : s.getMem (digitPtr g.d) = W g.e) :
    ∃ t, ColdSteps s 20 20 t ∧ Merge g i j j t x y ∧
      RegsPreserved gRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  let z := i - T.tip0
  have a0 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786432#64 = W (qBase z + 0) := by
    rw [r.x8, r.x20, subW hi, TopE.shlN, ad8]; apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a8 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786440#64 = W (qBase z + 8) := by
    rw [r.x8, r.x20, subW hi, TopE.shlN, ad8]; apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a16 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786448#64 = W (qBase z + 16) := by
    rw [r.x8, r.x20, subW hi, TopE.shlN, ad8]; apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a32 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786464#64 = W (qBase z + 32) := by
    rw [r.x8, r.x20, subW hi, TopE.shlN, ad8]; apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a40 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786472#64 = W (qBase z + 40) := by
    rw [r.x8, r.x20, subW hi, TopE.shlN, ad8]; apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have a48 : ((s.getReg .x8 - s.getReg .x20) <<< 6) + 786480#64 = W (qBase z + 48) := by
    rw [r.x8, r.x20, subW hi, TopE.shlN, ad8]; apply congrArg (BitVec.ofNat 64); unfold qBase z; omega
  have al := r.align
  have ran := r.range
  have qa : qBase z % 8 = 0 := by unfold qBase; omega
  have qh : qBase z + 64 ≤ VM_LO := by unfold qBase z VM_LO; omega
  have run := symRun_cold_sound qLoad (CodeAt.sub codeAt_SG_ms_f 1 20 (by decide)) s pc (by
    simp only [Result.obligsSafe, qLoad.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, a0, a8, a16, a32, a40, a48, r.x9, W, ad8]
    repeat' apply And.intro
    all_goals first
      | exact avSafe_lo (by omega) (by omega)
      | exact avSafe (by omega) (by unfold MEMORY_BYTES at *; omega) (by omega))
  refine ⟨_, run, ⟨rfl, by rw [d]; rfl, r.x8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r.x25, digit⟩,
      SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  · simp only [Result.toState_getReg, qLoad.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat,
      Nat.reduceMod, r.x9, W, ad8, r.hd, r.x8, r.x20, subW hi, r.x25, d, ix]
    exact qHeader j (by omega) _
  · simp only [Result.toState_getReg, qLoad.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat,
      Nat.reduceMod, r.x8, r.x20, subW hi, r.x18, p, o]
    exact fWord 2 (by omega) hp
  all_goals
    simp only [Result.toState_getReg, qLoad.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod,
      a0, a8, a16, a32, a40, a48]
    simp only [NodeAt, W, ad8, Nat.add_assoc, Nat.reduceAdd] at l h
    first | exact l.1 | exact l.2.1 | exact l.2.2 | exact h.1 | exact h.2.1 | exact h.2.2

theorem finishMerge_hyb_at (hrb : validRegBase rb) {u v : MachineState} {m0 c0 nonce : Nat}
    (ht : TabOK T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (loc : Location g i j)
    (start : Start T s u) (sp : s.getReg .x2 = W T.F)
    (pre : HybRunAt rb s (pure ()) m0 (fun w _ c => w = v ∧ c.cycles ≤ c0 ∧ c.blocks = 0 ∧ c.calls = 0))
    (r : RegsPreserved gRegs u v) (m : ∀ p, v.getMem p = u.getMem p)
    (h : Merge g i j nonce v x y) :
    HybRunAt rb s (guardM g nonce x y) (m0 + (920 + 738 * cap 0 g.d)) (fun t y c =>
      c.cycles ≤ c0 + 905 + 740 * cap 0 g.d + (1 + cap 0 g.d) * ORACLE_QUERY_RISCV_CYCLES ∧
      c.blocks = 1 + cap 0 g.d ∧ c.calls = 1 + cap 0 g.d ∧
      Produced T i j s t y.1 y.2) := by
  have hbind : guardM g nonce x y = (pure () >>= fun _ => guardM g nonce x y) := by simp
  rw [hbind]
  refine pre.bind_flat fun w _ c₁ ⟨hw, hc1, hb1, hca1⟩ _ => ?_
  subst hw
  have body := mergeRun_hyb_at hrb ht hF_safe loc h ((r _ (by decide)).trans ((start.regs _).trans sp)) ((m _).trans start.link)
  refine body.conseq le_rfl fun t y c₂ ⟨hc2, hb2, hca2, a, f⟩ _ => ?_
  refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb1, hb2]; omega,
    by simp only [ExecCost.add, hca1, hca2]; omega,
    a.pc, a.low, a.high, a.zero, by rw [← loc.ptr]; exact a.bit, by rw [← loc.ptr]; exact a.mid, ?_, ?_⟩
  · intro reg hreg
    by_cases he : reg = .x1
    · rw [he]; exact a.link
    have hne : reg ∉ gRegs := fun z => (List.mem_cons.mp z).elim he hreg
    exact (f.regs _ hne).trans ((r _ hne).trans (start.regs _))
  · intro p hp
    have fm := f.mem
    rw [loc.ptr] at fm
    exact (fm p fun b hb => hp b (List.mem_cons_of_mem _ hb)).trans
      ((m p).trans (start.mem p fun b hb => hp b (by rw [List.mem_singleton.mp hb]; simp)))

theorem quarter_spec_4740_hyb_at (hrb : validRegBase rb) (ht : TabOK T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (hrow_safe : T.row i + 56 ≤ VM_LO ∨ VM_HI ≤ T.row i)
    (E : Env T s) (pc : s.pc = 0x4740#64)
    (flag : T.few = true) (tree : T.x2 = W pos) (hp : pos < 2 ^ 40)
    (header : T.w i.log2 6 = W (1280 + 2 * 2 ^ 28)) (atN : AtN T s i)
    (x25 : s.getReg .x25 = W j) (hj : j < 5) (lo : T.tip0 ≤ i) (hi : i < 2 * T.tip0)
    (bound : T.tip0 ≤ 256) (mult : T.tip0 % 4 = 0)
    (tops : List (Node × Node)) (ds : List Nat)
    (dg : ds.getD 1 0 ≤ cap 0 1) (digit : s.getMem (digitPtr 1) = W (ds.getD 1 0))
    (l : NodeAt s (W (qBase (i - T.tip0))) (tops.getD (i - T.tip0) 0).1)
    (r : NodeAt s (W (qBase (i - T.tip0) + 32)) (tops.getD (i - T.tip0) 0).2) :
    HybRunAt rb s (tipP (ftsCtx pos tops ds) 0 (i - T.tip0) j) 5789 (fun t e c =>
      c.cycles ≤ 5786 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 7 ∧ c.calls = 7 ∧
      Produced T i j s t e.v e.mid ∧ e.li = 0 ∧ e.ri = 0) := by
  obtain ⟨al, lb, ub, _⟩ := slot_room (i := i) (j := j) (by omega) (by omega)
  let g : Param := ⟨pos, (i - T.tip0) / 4, 1, (i - T.tip0) % 4, ds.getD 1 0, slot i j,
    dg.trans_lt (by decide), al, lb, ub⟩
  have loc : Location g i j := ⟨show 1 < 2 by decide, dg, show (i - T.tip0) % 4 = i % 4 by omega, rfl⟩
  have hi' := ht.tip0
  obtain ⟨t, z, pt, start⟩ := save_f0_cold ht hF_safe pc E.sp
  have row := start.row ht E ⟨by omega, hi⟩ atN flag tree x25 header
  obtain ⟨v, z', a, rv, mv⟩ := qRun_cold (g := g) pt row hrow_safe lo (by omega) hj hp
    (start.node ht (by unfold qBase; omega) l) (start.node ht (by unfold qBase; omega) r)
    rfl rfl rfl rfl (start.digit (g := g) ht loc.depth digit)
  have hpre : HybRunAt rb s (pure ()) 441 (fun w _ c => w = v ∧ c.cycles ≤ 441 ∧ c.blocks = 0 ∧ c.calls = 0) :=
    (HybRunAt.of_cold_steps hrb (z.trans z')).conseq le_rfl fun _ _ _ ⟨h1, _, h3, h4, h5⟩ _ => ⟨h1, h3, h4, h5⟩
  have body := finishMerge_hyb_at hrb ht hF_safe loc start E.sp hpre rv mv a
  have eq : tipP (ftsCtx pos tops ds) 0 (i - T.tip0) j =
      (guardM g j (tops.getD (i - T.tip0) 0).1 (tops.getD (i - T.tip0) 0).2 >>= fun v => pure (PEnt.mk v.1 0 0 v.2)) := by
    rw [guardM, bind_assoc]; rfl
  rw [eq]
  refine (body.bind_flat (m₂ := 0) fun u y c₁ ⟨hcy, hb, hca, p⟩ _ =>
    (HybRunAt.ret (PEnt.mk y.1 0 0 y.2)).conseq le_rfl fun _ _ c₂ ⟨hteq, hyeq, hc2⟩ _ => by
      subst hteq; subst hyeq; subst hc2
      have hcap : cap 0 g.d = 6 := rfl
      rw [hcap] at hcy hb hca
      exact ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb],
        by simp only [ExecCost.add, hca], p, rfl, rfl⟩).conseq (m₂ := 5789) (by dsimp only [g]; decide) (fun _ _ _ x _ => x)

theorem quarter_spec_hyb_at (hrb : validRegBase rb) (ht : TabOK T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (hrow_safe : T.row i + 56 ≤ VM_LO ∨ VM_HI ≤ T.row i)
    (E : Env T s) (pc : s.pc = SG_PC_ms_htip)
    (flag : T.few = true) (tree : T.x2 = W pos) (hp : pos < 2 ^ 40)
    (header : T.w i.log2 6 = W (1280 + 2 * 2 ^ 28)) (atN : AtN T s i)
    (x25 : s.getReg .x25 = W j) (hj : j < 5) (lo : T.tip0 ≤ i) (hi : i < 2 * T.tip0)
    (bound : T.tip0 ≤ 256) (mult : T.tip0 % 4 = 0)
    (tops : List (Node × Node)) (ds : List Nat)
    (dg : ds.getD 1 0 ≤ cap 0 1) (digit : s.getMem (digitPtr 1) = W (ds.getD 1 0))
    (l : NodeAt s (W (qBase (i - T.tip0))) (tops.getD (i - T.tip0) 0).1)
    (r : NodeAt s (W (qBase (i - T.tip0) + 32)) (tops.getD (i - T.tip0) 0).2) :
    HybRunAt rb s (tipP (ftsCtx pos tops ds) 0 (i - T.tip0) j) 5831 (fun t e c =>
      c.cycles ≤ 5828 + 7 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 7 ∧ c.calls = 7 ∧
      Produced T i j s t e.v e.mid ∧ e.li = 0 ∧ e.ri = 0) := by
  have z := symRun_cold_sound qBranch (CodeAt.sub codeAt_SG_ms_htip 0 1 (by decide)) s pc trivial
  have hflag : s.getReg .x23 = 127#64 := by rw [E.s7, flag]; rfl
  have p : (qBranch.res.toState s).pc = 0x19dc#64 := by
    simp only [Result.toState_pc, qBranch.res, M167_2832.Machine.Rv.E.eval, CmpOp.eval, hflag]; rfl
  have y := symRun_cold_sound qJump (CodeAt.sub codeAt_SG_ms_htip 13 1 (by decide)) _ p trivial
  let s1 := qJump.res.toState (qBranch.res.toState s)
  have zy : ColdSteps s 2 2 s1 := z.trans y
  have hreg1 : ∀ reg, s1.getReg reg = s.getReg reg := fun reg => by cases reg <;> rfl
  have hmem1 : ∀ p, s1.getMem p = s.getMem p := fun _ => rfl
  have hE1 : Env T s1 := ⟨E.sp, E.s2, E.s3, E.s4, E.s5, E.s6, E.s7, E.tab, E.inp⟩
  have body := quarter_spec_4740_hyb_at hrb ht hF_safe hrow_safe hE1 rfl flag tree hp header atN x25 hj
    lo hi bound mult tops ds dg digit l r
  refine (HybRunAt.steps_then hrb zy body).conseq (by decide)
    fun u e c ⟨c0, c', _, hc0c, hc0b, hc0ca, ⟨hcy, hb, hca, prod, hli, hri⟩, _, hceq⟩ _ => by
      refine ⟨by simp only [ExecCost.add, hceq] at *; omega,
        by simp only [ExecCost.add, hceq, hc0b, hb],
        by simp only [ExecCost.add, hceq, hc0ca, hca],
        ⟨prod.pc, prod.low, prod.high, prod.zero, prod.bit, prod.mid,
          fun reg hreg => (prod.regs reg hreg).trans (hreg1 reg),
          fun p hp' => (prod.mem p hp').trans (hmem1 p)⟩, hli, hri⟩

/-! ### Cold + Hybrid `GuardJoin` (entry at `0x47c0#64` via patched stub `3568`) -/

theorem stub3568_start_hyb_at (hrb : validRegBase rb) (ht : TabOK T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (pc : s.pc = 0x47c0#64) (sp : s.getReg .x2 = W T.F) :
    HybRunAt rb s (pure ()) 21 (fun t _ c =>
      t = (s.setMem (W (T.F + 120)) (s.getReg .x1)).setPC 0x47c4#64 ∧
      t.pc = 0x47c4#64 ∧ Start T s t ∧
      c.cycles ≤ 21 ∧ c.blocks = 0 ∧ c.calls = 0) := by
  obtain ⟨al, lo, hi⟩ := ht.F
  have haddr : s.getReg .x2 + 120#64 = W (T.F + 120) := by rw [sp]; exact ad8 _ _
  have hv : accessValid (s.getReg .x2 + 120#64) 8 = true := by
    rw [haddr]; exact ok (by omega) (by unfold MEMORY_BYTES at *; omega)
  have hsf : SafeWord (s.getReg .x2 + 120#64) := by
    rw [haddr]; exact safeWord_of (by omega) (by unfold MEMORY_BYTES at *; omega) (by omega)
  refine (HybRunAt.of_stub_3568 hrb pc hv hsf).conseq le_rfl fun t _ c ⟨hteq, _, hcy, hb, hca⟩ _ => ?_
  rw [haddr] at hteq
  refine ⟨hteq, by rw [hteq]; rfl, ?_, hcy, hb, hca⟩
  refine ⟨fun reg => by rw [hteq]; rfl, by rw [hteq, MachineState.getMem_setPC]; simp [MachineState.setMem, MachineState.getMem], ?_⟩
  intro p hp
  have := hp (stackWord T) (by simp)
  rw [hteq, MachineState.getMem_setPC, MachineState.getMem_setMem_ne]
  intro eq; rw [eq, tn (by unfold MEMORY_BYTES at *; omega)] at this; unfold stackWord at this; dsimp at this; omega

theorem loadJoin_cold (ht : TabOK T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (hrow_safe : T.row i + 56 ≤ VM_LO ∨ VM_HI ≤ T.row i)
    (pc : s.pc = 0x47c4#64) (row : Row T i j pos d s)
    (hi : i < 256) (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = nodeLo0 x) (pair : s.getMem (W (T.F + 128)) = linkPair l r)
    (L : Child s a (2 * i) l x) (R : Child s b (2 * i + 1) r y) :
    ∃ t, ColdSteps s 18 18 t ∧ Loaded t T i j pos d x y ∧
      RegsPreserved gRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have cl : W (32 * l) + (W i <<< 11) + 6553624#64 = W (slot (2 * i) l + 24) := by
    rw [TopE.shlN, ad8, ad8]; apply congrArg (BitVec.ofNat 64); unfold slot; omega
  have cr : W (32 * r) + (W i <<< 11) + 6554648#64 = W (slot (2 * i + 1) r + 24) := by
    rw [TopE.shlN, ad8, ad8]; apply congrArg (BitVec.ofNat 64); unfold slot; omega
  have al := L.al; have ar := R.al; have ul := L.hi; have ur := R.hi
  obtain ⟨la, _, lu, _⟩ := slot_room (i := 2 * i) (by omega) L.bound
  obtain ⟨ra', _, ru, _⟩ := slot_room (i := 2 * i + 1) (by omega) R.bound
  have fa := ht.F
  have ta := row.align; have tu := row.range
  have left := leftOff L.bound R.bound
  have right := rightOff L.bound R.bound
  have z := symRun_cold_sound jLoad (CodeAt.sub codeAt_SG_ms_f 33 18 (by decide)) s pc (by
    simp only [Result.obligsSafe, jLoad.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, row.x8, row.x9, row.sp, ha, hb, BitVec.add_zero, ad8, pair, left, right, cl, cr]
    repeat' apply And.intro
    all_goals first
      | exact avSafe_lo (by omega) (by unfold VM_LO; omega)
      | exact avSafe (by omega) (by unfold MEMORY_BYTES at *; omega) (by omega))
  have bd := ht.tip0
  have shift : W T.tip0 >>> 1 = W (T.tip0 / 2) := shrW _ (by omega)
  refine ⟨_, z, ⟨?_, row.sp, ?_, row.x8, ?_, x12, ?_, ?_, ?_, ?_, ?_, row.x18, row.x20, row.x25⟩,
      SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  · simp only [Result.toState_pc, jLoad.res, E.eval, BinOp.eval, CmpOp.eval, row.x8, row.x20,
      BitVec.reduceToNat, Nat.reduceMod, shift, BitVec.ult, decide_eq_true_eq,
      bv_ofNat_toNat_of_lt (show i < 2 ^ 64 by omega),
      bv_ofNat_toNat_of_lt (show T.tip0 / 2 < 2 ^ 64 by omega)]
  · change s.getReg .x20 >>> 1 = _; rw [row.x20, shift]
  all_goals
    simp only [Result.toState_getReg, jLoad.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod,
      row.x8, row.x9, row.sp, ha, hb, ad8, pair, left, right, cl, cr]
    first | exact row.hd | exact L.high | exact L.bit | exact R.low | exact R.high | exact R.bit

theorem halfLoad_cold (ld : Loaded s T i j pos 1 x y)
    (lo : T.tip0 / 2 ≤ i) (hi : i < 256) (hp : pos < 2 ^ 40)
    (d : g.d = 0) (p : g.pos = pos) (o : g.ow = (i - T.tip0 / 2) / 2) (ix : g.idx = (i - T.tip0 / 2) % 2)
    (digit : s.getMem (digitPtr g.d) = W g.e) :
    ∃ t, ColdSteps s 8 8 t ∧ Merge g i j 0 t x y ∧
      RegsPreserved gRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have z := symRun_cold_sound jHalf (CodeAt.sub codeAt_SG_ms_f 51 8 (by decide)) s
    (ld.pc.trans (if_neg (Nat.not_lt.mpr lo))) trivial
  refine ⟨_, z, ⟨rfl, by rw [d]; rfl, ld.x8, ?_, ?_, ld.x12, ld.x13, ld.x14, ld.x15, ld.x16, ld.x17, ld.x25, digit⟩,
    SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  · simp only [Result.toState_getReg, jHalf.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat,
      Nat.reduceMod, ld.x10, ld.x5, ld.x8, subW lo, and1, d, ix]
    exact localHdr 1 (by decide) (by omega)
  · simp only [Result.toState_getReg, jHalf.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat,
      Nat.reduceMod, ld.x5, ld.x8, subW lo, ld.x18, p, o]
    exact fWord 1 (by omega) hp

/-- Hybrid F-tree half join entered at `0x47c0#64` (slot 3568 patched to `sd ra, 120(sp)`),
with `x12 = nodeLo0 (left.at' l)` preloaded by native `ms_search_u`. -/
theorem half_spec_hyb_at (hrb : validRegBase rb) (ht : TabOK T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (hrow_safe : T.row i + 56 ≤ VM_LO ∨ VM_HI ≤ T.row i)
    (E : Env T s) (pc : s.pc = 0x47c0#64)
    (flag : T.few = true) (tree : T.x2 = W pos) (hp : pos < 2 ^ 40)
    (header : T.w i.log2 6 = W (1280 + 1 * 2 ^ 28)) (atN : AtN T s i)
    (x25 : s.getReg .x25 = W j) (hj : j < 24)
    (lo : T.tip0 / 2 ≤ i) (hi : i < T.tip0) (bd : T.tip0 ≤ 256) (minT : 64 ≤ T.tip0)
    (mult : T.tip0 % 4 = 0)
    (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (left right : PSt) (x12 : s.getReg .x12 = nodeLo0 (left.at' l))
    (pair : s.getMem (W (T.F + 128)) = linkPair l r)
    (L : Child s a (2 * i) l (left.at' l)) (R : Child s b (2 * i + 1) r (right.at' r))
    (tops : List (Node × Node)) (ds : List Nat)
    (dg : ds.getD 0 0 ≤ cap 0 0) (digit : s.getMem (digitPtr 0) = W (ds.getD 0 0)) :
    HybRunAt rb s (askP (ftsCtx pos tops ds) 1 (i - T.tip0 / 2) left right (l, r)) 5177 (fun t e c =>
      c.cycles ≤ 5172 + 6 * ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 6 ∧ c.calls = 6 ∧
      Produced T i j s t e.v e.mid ∧ e.li = l ∧ e.ri = r) := by
  obtain ⟨al, lb, ub, _⟩ := slot_room (i := i) (j := j) (by omega) (by omega)
  let g : Param := ⟨pos, (i - T.tip0 / 2) / 2, 0, (i - T.tip0 / 2) % 2, ds.getD 0 0, slot i j,
    dg.trans_lt (by decide), al, lb, ub⟩
  have loc : Location g i j := ⟨show 0 < 2 by decide, dg, show (i - T.tip0 / 2) % 2 = i % 2 by omega, rfl⟩
  let t0 := (s.setMem (W (T.F + 120)) (s.getReg .x1)).setPC 0x47c4#64
  have hst0 := stub3568_start_hyb_at hrb ht hF_safe pc E.sp
  have hstart : Start T s t0 := by
    have := ht.F
    refine ⟨fun _ => rfl, by simp [t0, MachineState.setPC, MachineState.setMem, MachineState.getMem], fun p hp' => ?_⟩
    have := hp' (stackWord T) (by simp)
    rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne]
    intro eq; rw [eq, tn (by unfold MEMORY_BYTES at *; omega)] at this; unfold stackWord at this; dsimp at this; omega
  have row := hstart.row ht E ⟨by omega, by omega⟩ atN flag tree x25 header
  have lt := L.keep (by omega) ht hstart
  have rt := R.keep (by omega) ht hstart
  have vp : t0.getMem (W (T.F + 128)) = linkPair l r := by
    have := ht.F
    exact (hstart.keep (a := T.F + 128) (by omega) (by omega)).trans pair
  obtain ⟨u, z1, ld, ru, mu⟩ := loadJoin_cold ht hF_safe hrow_safe (s := t0) rfl row (by omega) ha hb x12 vp lt rt
  have edig := hstart.digit (g := g) ht loc.depth digit
  obtain ⟨v, z2, mg, rv, mv⟩ := halfLoad_cold (g := g) ld lo (by omega) hp rfl rfl rfl rfl ((mu _).trans edig)
  have hpre : HybRunAt rb s (pure ()) 567 (fun w _ c => w = v ∧ c.cycles ≤ 567 ∧ c.blocks = 0 ∧ c.calls = 0) :=
    (hst0.then_steps_var (M := 26) hrb fun t1 _ c ⟨ht1, _, _, hcy, hb, hca⟩ _ => by
      subst ht1
      refine ⟨26, 26, v, le_rfl, z1.trans z2, fun _ hcs _ hcle =>
        ⟨rfl, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb], by simp only [ExecCost.add, hca]⟩⟩).conseq (by decide) (fun _ _ _ x _ => x)
  have body := finishMerge_hyb_at hrb ht hF_safe loc hstart E.sp hpre
    (ru.trans rv (fun _ z => z) (fun _ z => z)) (fun p => (mv p).trans (mu p)) mg
  have eq : askP (ftsCtx pos tops ds) 1 (i - T.tip0 / 2) left right (l, r) =
      (guardM g 0 (left.at' l) (right.at' r) >>= fun v => pure (PEnt.mk v.1 l r v.2)) := by
    rw [guardM, bind_assoc]; rfl
  rw [eq]
  refine (body.bind_flat (m₂ := 0) fun w y c₁ ⟨hcy, hb, hca, p⟩ _ =>
    (HybRunAt.ret (PEnt.mk y.1 l r y.2)).conseq le_rfl fun _ _ c₂ ⟨hteq, hyeq, hc2⟩ _ => by
      subst hteq; subst hyeq; subst hc2
      have hcap : cap 0 g.d = 5 := rfl
      rw [hcap] at hcy hb hca
      exact ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb],
        by simp only [ExecCost.add, hca], p, rfl, rfl⟩).conseq (m₂ := 5177) (by dsimp only [g]; decide) (fun _ _ _ x _ => x)

theorem ownerLoad_cold (ld : Loaded s T i j pos 0 x y) (lo : T.tip0 / 4 ≤ i) (hi : i < T.tip0 / 2)
    (bd : T.tip0 ≤ 256) (hp : pos < 2 ^ 40) :
    ∃ t, ColdSteps s 5 5 t ∧ OwnerCall t pos (i - T.tip0 / 4) x y ∧
      RegsPreserved gRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have z := symRun_cold_sound jOwner (CodeAt.sub codeAt_SG_ms_f 100 5 (by decide)) s
    (ld.pc.trans (if_pos hi)) trivial
  refine ⟨_, z, ⟨rfl, rfl, ld.x10, ?_, ld.x12, ld.x13, ld.x14, ld.x15, ld.x16, ld.x17⟩,
    SymState.regsPreserved rfl _ _, fun _ => rfl⟩
  have sh : W T.tip0 >>> 2 = W (T.tip0 / 4) := shrW _ (by omega)
  simp only [Result.toState_getReg, jOwner.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat,
    Nat.reduceMod, ld.x20, ld.x8, ld.x18, sh, subW lo]
  rw [BitVec.or_comm]
  exact TopE.owner_word hp (by omega)

theorem ownerRet_hyb_at (hrb : validRegBase rb) (ht : TabOK T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (pc : s.pc = 0x48e4#64) (sp : s.getReg .x2 = W T.F)
    (h12 : s.getReg .x12 = ADDR_HOUT) (out : Answer s ans) :
    HybRunAt rb s (pure ()) 115 (fun t _ c =>
      c.cycles ≤ 100 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      t.pc = s.getMem (W (T.F + 120)) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (W (T.F + 120)) ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x12 = 0#64 ∧
      RegsPreserved gRegs s t ∧ ∀ p, t.getMem p = s.getMem p) := by
  have := ht.F
  have z : ColdSteps s 2 2 (jRet.res.toState s) :=
    symRun_cold_sound jRet (CodeAt.sub codeAt_SG_ms_f 105 2 (by decide)) s pc (by
      simp only [Result.obligsSafe, jRet.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, ad8]
      exact avSafe (by omega) (by unfold MEMORY_BYTES at *; omega) (by omega))
  let v := jRet.res.toState s
  have link : v.getReg .x1 = s.getMem (W (T.F + 120)) := by
    simp only [v, Result.toState_getReg, jRet.res, RegFile.get, E.eval, BinOp.eval, sp, ad8]
  have v12 : v.getReg .x12 = ADDR_HOUT := h12
  have hnm := hyb_hout_nodem_at hrb v rfl ans v12 out.w0 out.w1 out.w2
  refine (HybRunAt.steps_then hrb z hnm).conseq (by decide)
    fun t _ c ⟨c0, c', _, hc0c, hc0b, hc0ca, ⟨hc', hb', hca', l, h, b, ⟨p, r, m⟩⟩, _, hceq⟩ _ => by
      rw [merkle_hiBit_zero (inMerkle_merkleNodeOf ans)] at b
      refine ⟨by simp only [ExecCost.add, hceq] at *; omega,
        by simp only [ExecCost.add, hceq, hc0b, hb'],
        by simp only [ExecCost.add, hceq, hc0ca, hca'],
        by rw [p, link], (r _ (by decide)).trans link, l, h, b,
        (SymState.regsPreserved (st := jRet.res.st) (clob := gRegs) rfl s _).trans r (fun _ z => z) (by decide),
        fun q => m q (by simp)⟩

theorem ownerBody_hyb_at (hrb : validRegBase rb) {v : MachineState} (ht : TabOK T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (start : Start T s t) (sp : s.getReg .x2 = W T.F) (h : OwnerCall v pos i x y)
    (r : RegsPreserved gRegs t v) (m : ∀ p, v.getMem p = t.getMem p) :
    HybRunAt rb v (hQuery (wireRootN pos i 0 x y)) 195 (fun u ans c =>
      c.cycles ≤ 162 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1 ∧
      PlainOut T s u (merkleNodeOf ans)) := by
  have hmerge := hyb_hash_merge_m_at hrb v h.pc KIND_BGS_NODE 0 (bgsWord1 pos 0 i) 0 0 x y
    h.x10 h.x11 h.x12 h.x13 h.x14 h.x15 h.x16 h.x17
  have hbind : hQuery (wireRootN pos i 0 x y) = (hQuery (wireRootN pos i 0 x y) >>= fun a => pure a) := by simp
  rw [hbind]
  refine (hmerge.bind_flat (m₂ := 115) fun w ans c₁ ⟨⟨pw, rw', mw⟩, w0, w1, w2, _, w12, hc1, hb1, hca1⟩ _ => ?_).conseq (by decide) (fun _ _ _ x _ => x)
  have pc : w.pc = 0x48e4#64 := by rw [pw, h.link]; decide
  have sp' := (rw' _ (by decide : Reg.x2 ∉ hashMergeMClob)).trans ((r _ (by decide)).trans ((start.regs _).trans sp))
  have sav : w.getMem (W (T.F + 120)) = s.getReg .x1 := by
    have := ht.F
    rw [mw _ (by intro p hp; rw [List.mem_singleton.mp hp, tn (by omega)]; right; change 0x1060 ≤ _; omega), m, start.link]
  refine ((ownerRet_hyb_at hrb ht hF_safe pc sp' w12 ⟨w0, w1, w2⟩).bind_flat (m₂ := 0)
    fun u _ c₂ ⟨hc2, hb2, hca2, pu, link, l, h', b, ru, mu⟩ _ =>
      (HybRunAt.ret ans).conseq le_rfl fun u' a_out c₃ ⟨hteq, hyeq, hc3⟩ _ => by
        subst hteq; subst hc3; rw [hyeq]
        rw [sav] at link pu
        refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb1, hb2],
          by simp only [ExecCost.add, hca1, hca2],
          pu, l, h', b, merkle_hiBit_zero (inMerkle_merkleNodeOf ans), ?_, ?_⟩
        · intro reg hreg
          by_cases eq : reg = .x1
          · rw [eq]; exact link
          have ne : reg ∉ gRegs := fun z => (List.mem_cons.mp z).elim eq hreg
          exact (ru _ ne).trans ((rw'.mono (by decide : ∀ j ∈ hashMergeMClob, j ∈ gRegs) reg ne).trans
            ((r _ ne).trans (start.regs _)))
        · intro p hp
          rw [mu, mw _ (fun b hb => hp b (by rw [List.mem_singleton.mp hb]; exact List.mem_cons_self)), m]
          exact start.mem _ fun b hb => hp b (List.mem_cons_of_mem _ hb)).conseq le_rfl (fun _ _ _ x _ => x)

/-- Hybrid F-tree owner join entered at `0x47c0#64` (slot 3568 patched to `sd ra, 120(sp)`),
with `x12 = nodeLo0 (left.at' l)` preloaded by native `ms_search_u`. -/
theorem owner_spec_hyb_at (hrb : validRegBase rb) (ht : TabOK T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (hrow_safe : T.row i + 56 ≤ VM_LO ∨ VM_HI ≤ T.row i)
    (E : Env T s) (pc : s.pc = 0x47c0#64)
    (flag : T.few = true) (tree : T.x2 = W pos) (hp : pos < 2 ^ 40)
    (header : T.w i.log2 6 = W 1280) (atN : AtN T s i)
    (x25 : s.getReg .x25 = W j)
    (lo : T.tip0 / 4 ≤ i) (hi : i < T.tip0 / 2) (bd : T.tip0 ≤ 256) (minT : 64 ≤ T.tip0)
    (ha : s.getReg .x10 = W a) (hb : s.getReg .x11 = W b)
    (left right : PSt) (x12 : s.getReg .x12 = nodeLo0 (left.at' l))
    (pair : s.getMem (W (T.F + 128)) = linkPair l r)
    (L : Child s a (2 * i) l (left.at' l)) (R : Child s b (2 * i + 1) r (right.at' r))
    (tops : List (Node × Node)) (ds : List Nat) :
    HybRunAt rb s (askP (ftsCtx pos tops ds) 2 (i - T.tip0 / 4) left right (l, r)) 699 (fun t e c =>
      c.cycles ≤ 666 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1 ∧
      PlainOut T s t e.v ∧ e.mid = 0 ∧ e.li = l ∧ e.ri = r) := by
  let t0 := (s.setMem (W (T.F + 120)) (s.getReg .x1)).setPC 0x47c4#64
  have hst0 := stub3568_start_hyb_at hrb ht hF_safe pc E.sp
  have hstart : Start T s t0 := by
    have := ht.F
    refine ⟨fun _ => rfl, by simp [t0, MachineState.setPC, MachineState.setMem, MachineState.getMem], fun p hp' => ?_⟩
    have := hp' (stackWord T) (by simp)
    rw [MachineState.getMem_setPC, MachineState.getMem_setMem_ne]
    intro eq; rw [eq, tn (by unfold MEMORY_BYTES at *; omega)] at this; unfold stackWord at this; dsimp at this; omega
  have row := hstart.row (d := 0) ht E ⟨by omega, by omega⟩ atN flag tree x25 header
  have lt := L.keep (by omega) ht hstart
  have rt := R.keep (by omega) ht hstart
  have vp : t0.getMem (W (T.F + 128)) = linkPair l r := by
    have := ht.F
    exact (hstart.keep (a := T.F + 128) (by omega) (by omega)).trans pair
  obtain ⟨u, z1, ld, ru, mu⟩ := loadJoin_cold ht hF_safe hrow_safe (s := t0) rfl row (by omega) ha hb x12 vp lt rt
  obtain ⟨v, z2, oc, rv, mv⟩ := ownerLoad_cold ld lo hi bd hp
  have hpre : HybRunAt rb s (pure ()) 504 (fun w _ c => w = v ∧ c.cycles ≤ 504 ∧ c.blocks = 0 ∧ c.calls = 0) :=
    (hst0.then_steps_var (M := 23) hrb fun t1 _ c ⟨ht1, _, _, hcy, hb, hca⟩ _ => by
      subst ht1
      refine ⟨23, 23, v, le_rfl, z1.trans z2, fun _ hcs _ hcle =>
        ⟨rfl, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb], by simp only [ExecCost.add, hca]⟩⟩).conseq (by decide) (fun _ _ _ x _ => x)
  have body := ownerBody_hyb_at hrb ht hF_safe hstart E.sp oc (ru.trans rv (fun _ z => z) (fun _ z => z))
    (fun p => (mv p).trans (mu p))
  simp only [askP, ftsCtx, pure_bind]
  have hbind : (do let a ← hQuery (wireRootN pos (i - T.tip0 / 4) 0 (left.at' l) (right.at' r)); pure (PEnt.mk (merkleNodeOf a) l r 0)) =
      (pure () >>= fun _ => (hQuery (wireRootN pos (i - T.tip0 / 4) 0 (left.at' l) (right.at' r)) >>= fun a => pure (PEnt.mk (merkleNodeOf a) l r 0))) := by simp
  rw [hbind]
  refine (hpre.bind_flat (m₂ := 195) fun w _ c₁ ⟨hw, hc1, hb1, hca1⟩ _ => ?_).conseq (by decide) (fun _ _ _ x _ => x)
  subst hw
  refine (body.map (fun a => PEnt.mk (merkleNodeOf a) l r 0)).conseq le_rfl ?_
  rintro t _ c₂ ⟨a, ⟨hc2, hb2, hca2, po⟩, rfl⟩ _
  exact ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add, hb1, hb2],
    by simp only [ExecCost.add, hca1, hca2], po, rfl, rfl, rfl⟩

end HybridCold

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard
