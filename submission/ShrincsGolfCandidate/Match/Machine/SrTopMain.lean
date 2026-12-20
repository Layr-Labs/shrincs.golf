-- Modified 2026-12-19 (Yukon, K18 L1: the walk lemmas take `WalkW` (pop and put as properties; x1 = ra threaded where sp is; a put may take `xp` <= 2 more steps); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-18 (Yukon, R-p1: the grid put shares the walk's copy via an sp dispatcher)
-- R-p1: the T3 walk entry takes `walkBody`, its `LoopBack` and sp ≥ 0xf91000.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.SrGo
import ShrincsGolfCandidate.Match.Machine.SrRead


namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

abbrev gm (s : MachineState) (a : Nat) : Word := s.getMem (BitVec.ofNat 64 a)

theorem out_sub {r₁ r₂ : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r₁ s t) (hs : ∀ x ∈ r₁, ∃ y ∈ r₂, y.1 ≤ x.1 ∧ x.2 ≤ y.2) : MemEqOutside r₂ s t := fun a ha => h a fun x hx => by
  obtain ⟨y, hy, h1, h2⟩ := hs x hx
  have := ha y hy
  omega

def clearHi (T : Tab) := if T.tip0 = 412 then srTabHi else 0x610000

structure Pre (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 (T.F + 144)
  a0 : s.getReg .x10 = BitVec.ofNat 64 T.tb
  a1 : s.getReg .x11 = BitVec.ofNat 64 T.hp
  a2 : s.getReg .x12 = T.x2
  tab : ∀ d < 2 + T.extra, ∀ k < 8, gm s (T.tb + 64 * d + 8 * k) = T.w d k
  inp : Staged T s
  w0 : T.w 0 0 = BitVec.ofNat 64 T.tip0 ∧ T.w 0 1 = BitVec.ofNat 64 T.R ∧ T.w 0 2 = if T.few then 127#64 else 0#64
  hi : T.F + 144 ≤ T.tb
  cleared : ∀ i, T.Nd i → T.lb i + 8 * 2 ^ T.bt i ≤ clearHi T


theorem or_tbit (w : Word) : (w ||| tbit).toNat = if w.toNat / 2 ^ 48 % 2 = 1 then w.toNat else w.toNat + 2 ^ 48 := by
  have ht : tbit.toNat = 2 ^ 48 := rfl
  rw [BitVec.toNat_or, ht]
  split_ifs with h
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 48 = k
    · subst hk
      have : w.toNat.testBit 48 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using h
      simp [this]
    · simp [hk]
  · have h' : w.toNat.testBit 48 = false := by rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using h
    rw [Nat.or_comm]
    have := Nat.two_pow_add_eq_or_of_lt (i := 48) (b := w.toNat % 2 ^ 48) (Nat.mod_lt _ (by decide)) (w.toNat / 2 ^ 48)
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : 48 = k
    · subst hk
      rw [h', Nat.testBit_eq_decide_div_mod_eq, show (w.toNat + 2 ^ 48) / 2 ^ 48 = w.toNat / 2 ^ 48 + 1 by omega]
      simp; omega
    · simp only [hk, decide_false, Bool.false_or]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      rcases lt_or_gt_of_ne hk with hk | hk
      · obtain ⟨m, rfl⟩ : ∃ m, k = 48 + 1 + m := ⟨k - 49, by omega⟩
        rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, show (w.toNat + 2 ^ 48) / 2 ^ (48 + 1) = w.toNat / 2 ^ (48 + 1) by omega]
      · obtain ⟨m, hm⟩ : ∃ m, 48 = k + 1 + m := ⟨47 - k, by omega⟩
        rw [hm, pow_add, pow_succ, show w.toNat + 2 ^ k * 2 * 2 ^ m = w.toNat + 2 ^ k * (2 * 2 ^ m) by ring, Nat.add_mul_div_left _ _ (by positivity)]
        congr 1; simp only [eq_iff_iff]; omega

def LwM (es : List PEnt) (x : Nat) (w w' : Word) : Prop := w' = w ∨ w' = w ||| tbit ∧ Twin es x

theorem LwM.f32 {es : List PEnt} {x : Nat} {w w' : Word} (h : LwM es x w w') : w'.toNat / 2 ^ 32 % 2 ^ 16 = w.toNat / 2 ^ 32 % 2 ^ 16 ∧ w'.toNat % 2 ^ 32 = w.toNat % 2 ^ 32 := by
  rcases h with rfl | ⟨rfl, -⟩
  · exact ⟨rfl, rfl⟩
  · rw [or_tbit]; split_ifs <;> omega


theorem key_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x y : Nat} (hx : x < es.length) (hy : y < es.length) :
    keyAt s eb x = keyAt s eb y ↔ (es.getD x default).v = (es.getD y default).v := by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := h x hx
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := h y hy
  unfold keyAt
  rw [a1, a2, b1, b2]
  constructor
  · intro e
    have q1 := (nodeLo1 (es.getD x default).v).isLt
    have q2 := (nodeLo1 (es.getD y default).v).isLt
    exact S2795.node_eq_of_parts (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (a3.trans b3.symm)
  · intro e; rw [e]

theorem dup_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x : Nat} (hx : x < es.length) : Dup (keyAt s eb) es.length x ↔ Twin es x := by
  have gv : ∀ y (hy : y < es.length), (es.map PEnt.v)[y]'(by simpa using hy) = (es.getD y default).v := fun y hy => by rw [List.getElem_map, List.getD_eq_getElem _ _ hy]
  unfold Twin
  rw [Nat.lt_iff_add_one_le, ← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
  constructor
  · rintro ⟨y, hy, ne, e⟩
    rw [key_iff h hy hx] at e
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨⟨y, by simpa using hy⟩, ⟨x, by simpa using hx⟩, l, by simpa [gv y hy] using e.symm, by simpa using (gv x hx).symm⟩
    · exact ⟨⟨x, by simpa using hx⟩, ⟨y, by simpa using hy⟩, l, by simpa using (gv x hx).symm, by simpa [gv y hy] using e.symm⟩
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩, l, e1, e2⟩
    have hn' : n < es.length := by simpa using hn
    have hm' : m < es.length := by simpa using hm
    have l : n < m := l
    rw [List.get_eq_getElem, gv n hn'] at e1
    rw [List.get_eq_getElem, gv m hm'] at e2
    by_cases c : n = x
    · exact ⟨m, hm', by omega, (key_iff h hm' hx).2 e2.symm⟩
    · exact ⟨n, hn', c, (key_iff h hn' hx).2 e1.symm⟩

theorem nodup_iff (es : List PEnt) : (es.map PEnt.v).Nodup ↔ ∀ x < es.length, ¬ Twin es x := by
  rw [List.nodup_iff_forall_not_duplicate]
  unfold Twin
  constructor
  · intro h x _ c; exact h _ (List.duplicate_iff_two_le_count.2 c)
  · intro h v c
    obtain ⟨x, hx, e⟩ := List.getElem_of_mem c.mem
    have hx' : x < es.length := by simpa using hx
    refine h x hx' ?_
    have : (es.getD x default).v = v := by rw [← e, List.getElem_map, List.getD_eq_getElem _ _ hx']
    rw [this]; exact List.duplicate_iff_two_le_count.1 c


theorem use_len (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat), PathInv (fun y : List PEnt × List Nat => y.2.length ≤ out.length + ps.length) (useP c k i l r F ps es out)
  | [], _, _ => le_rfl
  | p :: ps, es, out => by
    unfold useP
    split
    · exact PathInv.mono (use_len c k i l r F ps _ _) fun _ h => by simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega
    · exact PathInv.bind (path_triv _) fun e _ => PathInv.mono (use_len c k i l r F ps _ _) fun _ h => by simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega

theorem batch_len (c : Ctx) (plain : Signer.Plain c) : ∀ (t : Tr) (k i : Nat) (st : PSt), Wf t st → PathInv (fun y : PSt × Nat × List Nat => y.2.2.length ≤ t.cap) (batchP c t k i st)
  | .tip r, k, i, .tip es, w => by
    rw [batchP]
    refine PathInv.bind (tips_wf c plain k i _ es w.2) fun es' h => ?_
    have h1 := h.1
    have h2 := w.1
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range, Tr.cap]; omega
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [batchP]
    refine PathInv.bind (batch_wf c plain tl _ _ l w.2.2.1) fun ⟨l', nl, ul⟩ _ => PathInv.bind (batch_wf c plain tr _ _ r w.2.2.2) fun ⟨r', nr, ur⟩ _ => ?_
    refine PathInv.bind (path_triv _) fun F _ => PathInv.bind (use_len c k i _ _ F _ _ _) fun o ho => ?_
    refine (List.length_filter_le _ _).trans (ho.trans ?_)
    rw [List.length_nil, Nat.zero_add, List.length_take, Tr.cap]; omega
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

variable {image : Image}

theorem Amt.inv {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : Amt image s i K Q) (hP : PathInv P i) :
    Amt image s i K fun t a k m => Q t a k m ∧ P a :=
  (SimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, p⟩ _ => ⟨k, h0, h1, h2, h3, p⟩

theorem tot_hard : ∀ {t : Tr} {st : PSt}, Even t st → tot st ≤ t.hardAt
  | .tip _, .tip _, h => h
  | .join .., .join .., h => by
    have h1 := tot_hard h.2.2.2.1
    have h2 := tot_hard h.2.2.2.2
    have h3 := h.1
    simp only [tot, Tr.hardAt]; omega
  | .tip _, .join .., e => e.elim
  | .join .., .tip _, e => e.elim

end ShrincsGolfCandidate.S2769.Machine.Sr.Top

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Scheme
open Packed

variable {im : Image} {pc : Word} {m : Nat} {s : MachineState}

private def asStored (tip : Bool) (a : PSt) := PSt.tip (a.es.mapIdx (record tip))

private theorem stored_len (tip : Bool) (a : PSt) : (asStored tip a).es.length = a.es.length := by
  simp [asStored,PSt.es]

private theorem stored_value (tip : Bool) (a : PSt) (j : Nat) :
    (asStored tip a).at' j = a.at' j := by
  change ((a.es.mapIdx (record tip)).getD j default).v = (a.es.getD j default).v
  by_cases hj : j < a.es.length
  · simp [List.getD_eq_getElem?_getD,hj,record]
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hj)]

theorem stored_pairs (m : Nat) (l r : PSt) (tl tr : Bool) (L R : List Nat) :
    pairsP m (.tip (l.es.mapIdx (record tl))) (.tip (r.es.mapIdx (record tr))) L R =
      pairsP m l r L R := by
  change pairsP m (asStored tl l) (asStored tr r) L R = _
  simp only [pairsP,stored_value]

private theorem wf_value {t : Tr} {a : PSt} {j : Nat} (wf : Wf t a) (hj : j < a.es.length) :
    InMerkle (a.at' j) := by
  cases t <;> cases a
  · exact wf.2 _ (getD_mem hj)
  · exact wf.elim
  · exact wf.elim
  · exact (wf.1 _ (getD_mem hj)).1

private theorem steps_bound {n cost : Nat} {t : MachineState} (run : Steps im s n cost t) :
    n ≤ cost := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

structure RootInputAt (pc : Word) (d : Plan) (m start : Nat) (l r : PSt)
    (L R : List Nat) (s : MachineState) : Prop where
  enter : s.pc = pc
  positive : 0 < m
  bound : m ≤ 2^20
  bucketAlign : d.bucket 1 % 8 = 0
  bucketEnd : d.bucket 1+8*m ≤ MEMORY_BYTES
  leftAlign : d.entry 2 % 8 = 0
  rightAlign : d.entry 3 % 8 = 0
  leftEnd : d.entry 2+24*l.es.length ≤ d.entry 3
  rightEnd : d.entry 3+24*r.es.length ≤ d.bucket 1
  small : r.es.length < 65536
  rowEnd : stateAddr 1+56 ≤ d.entry 3
  distinct : R.Nodup
  arrayAlign : start%2 = 0
  arrayEnd : start+2*R.length ≤ MEMORY_BYTES
  separate : start+2*R.length ≤ d.entry 3 ∨ d.bucket 1+8*m ≤ start
  scan : s.getReg .x11 = BitVec.ofNat 64 start
  last : s.getReg .x20 = BitVec.ofNat 64 (start+2*R.length)
  indices : ∀ j < R.length, (s.getHalfword (BitVec.ofNat 64 (start+2*j))).toNat =
    R.reverse.getD j 0+1
  row : RowAt s (stateAddr 1) m (d.bucket 1)
  base : s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1)
  leftBase : s.getReg .x21 = BitVec.ofNat 64 (d.entry 2)
  head : s.getReg .x24 = BitVec.ofNat 64 (hd1 L)
  rightBase : s.getReg .x10 = BitVec.ofNat 64 (d.entry 3)
  side : s.getReg .x17 = 1
  leftData : EntsAt s (d.entry 2) (l.es.mapIdx (record false))
  rightData : EntsAt s (d.entry 3) (r.es.mapIdx (record false))
  links : Chain 32 s (d.entry 2) L
  upper : ∀ j ∈ L, fld 48 s (d.entry 2) j = 0
  clear : ∀ k < m, s.getMem (BitVec.ofNat 64 (d.bucket 1+8*k)) = 0

def RootExit (pc : Word) (d : Plan) (m : Nat) (l r : PSt) (L R : List Nat)
    (s t : MachineState) : Prop :=
  RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30] s t ∧
  MemEqOutside [(d.entry 3,d.entry 3+24*r.es.length),(d.bucket 1,d.bucket 1+8*m)] s t ∧
  Payload s t (d.entry 3) r.es.length ∧
  match (pairsP m l r L R).head? with
  | none => t.pc = pc+268
  | some p => t.pc = pc+272 ∧ t.getReg .x12 = BitVec.ofNat 64 (p.1+1) ∧
      (t.getReg .x7).toNat = p.2+1

theorem packed_root_run (hc : CodeAt im pc batchMatchCode)
    {d : Plan} {start : Nat} {l r : PSt} {L R : List Nat} {tl tr : Tr}
    (a : RootInputAt pc d m start l r L R s)
    (wl : Wf tl l) (wr : Wf tr r)
    (vl : ∀ j ∈ L, j < l.es.length) (vr : ∀ j ∈ R, j < r.es.length) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ 53*R.length+38*L.length+5 ∧
      RootExit pc d m l r L R s t := by
  obtain ⟨t,n,c,run,price,regs,mem,data,res⟩ :=
    batch_match_run hc a.positive a.bound a.bucketAlign a.bucketEnd a.leftAlign a.rightAlign
      (asStored false l) (asStored false r) L R
      (by rw [stored_len]; exact a.leftEnd) (by rw [stored_len]; exact a.rightEnd)
      (by rw [stored_len]; exact a.small) a.rowEnd a.distinct
      (fun j hj => by rw [stored_len,stored_value]; exact ⟨vl _ hj,.inl (wf_value wl (vl _ hj))⟩)
      (fun j hj => by rw [stored_len,stored_value]; exact ⟨vr _ hj,.inl (wf_value wr (vr _ hj))⟩)
      s a.enter start _ a.arrayAlign rfl a.arrayEnd a.separate a.scan a.last a.indices a.row
      a.base a.leftBase a.head a.rightBase a.side a.leftData a.rightData a.links a.upper a.clear
  rw [stored_len] at data mem
  unfold asStored at res
  rw [stored_pairs] at res
  exact ⟨t,n,c,run,steps_bound run,price,regs,mem,data,res⟩

abbrev Child := PSt × Nat × List Nat

def fallback (c : Ctx) (m : Nat) (l r : Tr) (h : HalfP) :
    OracleComp HashSpec (Option (VT × VT)) := do
  let (a, _, L) ← batchP c l 8 0 h.l
  let (b, _, R) ← batchP c r 8 1 h.r
  pure ((pairsP m a b L R).head?.map fun p => (a.pick p.1, b.pick p.2))

def rootCost (l r : Tr) := 53*r.cap+38*l.cap+5

theorem batchRun (hc : CodeAt im pc batchMatchCode)
    {d : Plan} {start wl wr pick : Nat} {l r : Tr} {h : HalfP}
    (c : Ctx) (plain : Signer.Plain c)
    (wfL : Wf l h.l) (wfR : Wf r h.r)
    (left : MachineState → Child → Prop)
    (keep : MachineState → Child → Child → Prop)
    (done : MachineState → Option (VT × VT) → Prop)
    (leftRun : Amt im s (batchP c l 8 0 h.l) wl fun t a _ calls =>
      left t a ∧ calls + tot h.l ≤ l.hardAt)
    (rightRun : ∀ t a, left t a → Wf l a.1 → (∀ j ∈ a.2.2, j < a.1.es.length) →
      a.2.2.length ≤ l.cap →
      Amt im t (batchP c r 8 1 h.r) wr fun u b _ calls =>
        keep u a b ∧ RootInputAt pc d m start a.1 b.1 a.2.2 b.2.2 u ∧
        calls + tot h.r ≤ r.hardAt)
    (finish : ∀ u v a b, keep u a b → Wf l a.1 → Wf r b.1 →
      (∀ j ∈ a.2.2, j < a.1.es.length) → (∀ j ∈ b.2.2, j < b.1.es.length) →
      RootInputAt pc d m start a.1 b.1 a.2.2 b.2.2 u →
      RootExit pc d m a.1 b.1 a.2.2 b.2.2 u v →
      ∃ t n k, Steps im v n k t ∧ k ≤ pick ∧
        done t ((pairsP m a.1 b.1 a.2.2 b.2.2).head?.map fun p => (a.1.pick p.1,b.1.pick p.2))) :
    Amt im s (fallback c m l r h) (wl+wr+rootCost l r+pick) fun t z _ calls =>
      done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt := by
  unfold fallback
  refine Amt.bind (Amt.inv (Amt.inv leftRun (batch_wf c plain l _ _ _ wfL))
    (batch_len c plain l _ _ _ wfL)) (by omega) ?_
  rintro t ⟨a,na,L⟩ k ca hk ⟨⟨⟨post,cl⟩,wa,_,vl⟩,sl⟩
  have right := rightRun t (a,na,L) post wa vl sl
  refine Amt.bind (Amt.inv (Amt.inv right (batch_wf c plain r _ _ _ wfR))
    (batch_len c plain r _ _ _ wfR)) (by omega) ?_
  rintro u ⟨b,nb,R⟩ k' cb hk' ⟨⟨⟨saved,args,cr⟩,wb,_,vr⟩,sr⟩
  dsimp only at wa vl sl wb vr sr args
  obtain ⟨v,n,f,run,nf,bound,out⟩ := packed_root_run hc args wa wb vl vr
  obtain ⟨z,n',f',last,price,result⟩ := finish u v (a,na,L) (b,nb,R) saved wa wb vl vr args out
  have combined := run.trans last
  refine (Amt.steps (k1 := f+f') (K := 0) combined (steps_bound combined) le_rfl
    (Amt.pure ?_)).mono (by unfold rootCost; omega) (fun _ _ _ _ _ h => h)
  exact ⟨result,by omega⟩

structure LazyReady (fill : Word) (d : Plan) (ends : List (List Node))
    (m n : Nat) (l r : Tr) (s u : MachineState) (h : HalfP) : Prop where
  rows : Descriptors d u ends
  stack : u.getReg .x2 = s.getReg .x2
  table : u.getReg .x18 = 0x40000
  hash : u.getReg .x22 = 0x1000
  radix : u.getReg .x23 = 135
  mem : MemEqOutside [(0x1000,0x1060),(0x40000,0x50000),(0x700000,0xdad2a0)] s u
  tree : Packed.TreeAt d u (.join m n l r) 1 (.join [] h.l h.r h.s h.q.tail)
  leftCount : h.l.es.length = (h.s+1)/2
  rightCount : h.r.es.length = h.s/2
  evenL : Even l h.l
  evenR : Even r h.r
  goodL : Wf l h.l
  goodR : Wf r h.r
  pairs : ∀ p ∈ h.q, p.1 < h.l.es.length ∧ p.2 < h.r.es.length
  pdL : Pd l h.l
  pdR : Pd r h.r
  exit : match h.q with
    | [] => u.pc = fill+576
    | p::_ => u.pc = fill+584 ∧ u.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧
        u.getReg .x25 = BitVec.ofNat 64 (p.2+1)

set_option maxHeartbeats 450000 in
theorem walk_for_treeW {ra : Word} {xp : Nat} (hc : WalkW im pc ra xp) (loop : LoopBack im pc) (treeNo : Nat) :
    ∀ (d : Plan) (ends : List (List Node)) (m n : Nat) (l r : Tr) (s : MachineState),
    htShape 3 = .join m n l r → d.Valid → Descriptors d s ends →
    s.pc = pc → s.getReg .x8 = 1 → s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1) →
    s.getReg .x18 = 0x40000 → s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 →
    0xf91000 ≤ (s.getReg .x2).toNat → s.getReg .x1 = ra → s.getMem 0x1008 = BitVec.ofNat 64 treeNo → s.getMem 0x1030 = 0 → s.getMem 0x1038 = 0 →
    Packed.TreeAt d s (.join m n l r) 1 (.join [] (PSt.init l) (PSt.init r) 0 []) →
    Amt im s (fillP m (nextP (htCtx 3 treeNo ends) l 8 0) (nextP (htCtx 3 treeNo ends) r 8 1)
      (l.cap+r.cap) ⟨PSt.init l,PSt.init r,0,[]⟩)
      (192*(l.hardAt+r.hardAt)+512) fun t y cost calls =>
        Descriptors d t ends ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x18 = 0x40000 ∧ t.getReg .x22 = 0x1000 ∧ t.getReg .x23 = 135 ∧
        MemEqOutside [(0x1000,0x1060),(0x40000,0x50000),(0x700000,0xdad2a0)] s t ∧
        Packed.TreeAt d t (.join m n l r) 1 (.join [] y.2.l y.2.r y.2.s y.2.q.tail) ∧
        y.2.l.es.length = (y.2.s+1)/2 ∧ y.2.r.es.length = y.2.s/2 ∧
        Even l y.2.l ∧ Even r y.2.r ∧ calls = tot y.2.l + tot y.2.r ∧ cost ≤ 192*calls+512 ∧
        match y.2.q with
        | [] => t.pc = pc+576
        | p::_ => t.pc = pc+584 ∧ t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧
            t.getReg .x25 = BitVec.ofNat 64 (p.2+1) := by
  intro d ends m n l r s eq h hd hp x8 x9 x18 x22 x23 sp ra1 tree _ _ a
  let plan : WalkPlan := ⟨d,3,treeNo⟩
  have valid : plan.Valid := h
  have desc : WalkPlan.Descriptors plan s ends := hd
  have back {u : MachineState} (g : WalkPlan.Descriptors plan u ends) : Descriptors d u ends := g
  have loc : Located 3 (.join m n l r) 1 9 0 := eq ▸ located_top
  have rows : Rows plan s ends (.join m n l r) 1 9 0 := eq ▸ desc.1
  have ini : Filling plan m n l r 1 [] s ⟨PSt.init l,PSt.init r,0,[]⟩ :=
    ⟨a,Z.even_init (.join m n l r),indexed_init (.join m n l r)⟩
  obtain ⟨_,_,left,right⟩ := loc.join
  have run := fill_okW hc loop valid (next_okW hc loop valid (by decide) left)
    (next_okW hc loop valid (by decide) right) s [] _ (l.cap+r.cap) le_rfl (fun _ => rfl)
    desc rows hp ⟨x8,x9,x18⟩ x22 x23 sp ra1 tree ini
  have bound := loc.failure
  rw [Z.fz] at bound
  have ml := Z.most_hard l
  have mr := Z.most_hard r
  simp only [Z.have_init,Nat.add_zero,Nat.sub_zero] at run
  rw [← bind_pure (fillP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro u ⟨ok,b⟩ cost calls le ⟨f,_,⟨at',ev,idx⟩,num,exit⟩
  rw [Z.have_init,Z.have_init,Z.have_tot,Z.have_tot] at num
  have ev' := ev
  obtain ⟨_,ll,lr,el,er⟩ := ev
  have du := f.descriptors desc
  have base := (f.regs .x22 (by decide)).trans x22
  have zero := f.tree.trans tree
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at exit
    obtain ⟨bill,pu,empty⟩ := exit
    refine Amt.pure ⟨back du,f.regs _ (by decide),(f.regs _ (by decide)).trans x18,base,
      (f.regs _ (by decide)).trans x23,f.mem,?_,ll,lr,el,er,by simpa using num,by omega,?_⟩
    · rw [empty,List.tail_nil]; rwa [empty] at at'
    · dsimp only; rw [empty]; exact pu
  | true =>
    simp only [if_true] at exit
    obtain ⟨bill,pu,ne,here,head⟩ := exit
    obtain ⟨bl,br,step,q⟩ := b
    cases q with
    | nil => exact absurd rfl ne
    | cons p q =>
      have ru := f.rows rows
      obtain ⟨t,z,hz,step',pt,lx,rx,reg,mem,cur,_⟩ :=
        take_runW hc u pu valid du ru at' ev' (idx.1 p List.mem_cons_self) (by decide)
          (by decide) here base zero head
      have out : MemEqOutside (joinRange 1) u t := by
        intro j hj
        apply mem
        simp only [joinRange,takeRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
          implies_true,and_true] at hj ⊢
        omega
      have fixed := f.trans (ask_fixed (d := plan) (by change 1 < 824; decide) reg out)
      have next := (at'.take valid ru ev' idx (fun _ => rfl) out cur).2
      refine (Amt.steps (k1 := 38) (K := 0) step' hz hz (Amt.pure ?_)).mono
        (by omega) (fun _ _ _ _ _ g => g)
      exact ⟨back (fixed.descriptors desc),fixed.regs _ (by decide),(fixed.regs _ (by decide)).trans x18,
        (fixed.regs _ (by decide)).trans x22,(fixed.regs _ (by decide)).trans x23,fixed.mem,
        next,ll,lr,el,er,by simpa using num,by omega,by simpa using pt,lx,rx⟩

/-- Yukon K18 L1: kept name; x1 is whatever it is. -/
theorem walk_for_tree (hc : CodeAt im pc walkBody) (loop : LoopBack im pc) (treeNo : Nat) :
    ∀ (d : Plan) (ends : List (List Node)) (m n : Nat) (l r : Tr) (s : MachineState),
    htShape 3 = .join m n l r → d.Valid → Descriptors d s ends →
    s.pc = pc → s.getReg .x8 = 1 → s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1) →
    s.getReg .x18 = 0x40000 → s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 →
    0xf91000 ≤ (s.getReg .x2).toNat → s.getMem 0x1008 = BitVec.ofNat 64 treeNo → s.getMem 0x1030 = 0 → s.getMem 0x1038 = 0 →
    Packed.TreeAt d s (.join m n l r) 1 (.join [] (PSt.init l) (PSt.init r) 0 []) →
    Amt im s (fillP m (nextP (htCtx 3 treeNo ends) l 8 0) (nextP (htCtx 3 treeNo ends) r 8 1)
      (l.cap+r.cap) ⟨PSt.init l,PSt.init r,0,[]⟩)
      (192*(l.hardAt+r.hardAt)+512) fun t y cost calls =>
        Descriptors d t ends ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x18 = 0x40000 ∧ t.getReg .x22 = 0x1000 ∧ t.getReg .x23 = 135 ∧
        MemEqOutside [(0x1000,0x1060),(0x40000,0x50000),(0x700000,0xdad2a0)] s t ∧
        Packed.TreeAt d t (.join m n l r) 1 (.join [] y.2.l y.2.r y.2.s y.2.q.tail) ∧
        y.2.l.es.length = (y.2.s+1)/2 ∧ y.2.r.es.length = y.2.s/2 ∧
        Even l y.2.l ∧ Even r y.2.r ∧ calls = tot y.2.l + tot y.2.r ∧ cost ≤ 192*calls+512 ∧
        match y.2.q with
        | [] => t.pc = pc+576
        | p::_ => t.pc = pc+584 ∧ t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧
            t.getReg .x25 = BitVec.ofNat 64 (p.2+1) := by
  intro d ends m n l r s eq h hd hp x8 x9 x18 x22 x23 sp tree z6 z7 a
  exact walk_for_treeW (walk_w hc (s.getReg .x1)) loop treeNo d ends m n l r s eq h hd hp x8 x9 x18
    x22 x23 sp rfl tree z6 z7 a

/-- Full-modulus T3 composition from the walk entry. Both fallback cases
credit the entries already made by the walk against the subtree budget.
The accepted path must complete the twin test and pick without a HASH. -/
theorem top_spec_treeW (treeNo : Nat) {ra : Word} {xp : Nat} {d : Plan} {ends : List (List Node)} {n K : Nat} {l r : Tr}
    (walk : WalkW im pc ra xp) (back : LoopBack im pc)
    (shape : htShape 3 = .join m n l r) (valid : d.Valid)
    (descs : Descriptors d s ends) (enter : s.pc = pc)
    (root : s.getReg .x8 = 1) (row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1))
    (base : s.getReg .x18 = 0x40000) (hash : s.getReg .x22 = 0x1000)
    (radix : s.getReg .x23 = 135) (sp : 0xf91000 ≤ (s.getReg .x2).toNat) (ra1 : s.getReg .x1 = ra)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeNo) (z6 : s.getMem 0x1030 = 0) (z7 : s.getMem 0x1038 = 0)
    (init : Packed.TreeAt d s (.join m n l r) 1 (.join [] (PSt.init l) (PSt.init r) 0 []))
    (room : 192*(l.hardAt+r.hardAt) ≤ K)
    (done : MachineState → Option (VT × VT) → Prop)
    (accept : ∀ u h p q, LazyReady pc d ends m n l r s u h → h.q = p::q →
      (h.l.twins || h.r.twins) = false →
      ∃ t j k, Steps im u j k t ∧ k+192*(tot h.l+tot h.r) ≤ K ∧
        done t (some (h.l.pick p.1,h.r.pick p.2)))
    (batch : ∀ u h, LazyReady pc d ends m n l r s u h →
      (h.q = [] ∨ (h.l.twins || h.r.twins) = true) →
      Amt im u (fallback (htCtx 3 treeNo ends) m l r h) (K-192*(tot h.l+tot h.r)) fun t z _ calls =>
        done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt) :
    Amt im s (searchP (htCtx 3 treeNo ends) (htShape 3) (htHeight 3)) (K+512) fun t z _ calls =>
      done t z ∧ calls ≤ l.hardAt+r.hardAt := by
  let c := htCtx 3 treeNo ends
  have plain : Signer.Plain c := fun _ _ _ => rfl
  have lazyRun := walk_for_treeW walk back treeNo d ends m n l r s shape valid descs enter root row
    base hash radix sp ra1 tree z6 z7 init
  have wf := fill_wf (b := m) (next_wf c plain l 8 0) (next_wf c plain r 8 1) (l.cap+r.cap)
    ⟨PSt.init l,PSt.init r,0,[]⟩ ⟨PSt.init l,PSt.init r,0,[]⟩
    ⟨wf_init l,wf_init r,le_rfl,le_rfl,by simp⟩
  have pd := top_pd c m n (l.cap+r.cap) l r 8 0 1
  rw [shape,show htHeight 3 = 9 from rfl,searchP]
  refine Amt.bind (Amt.inv (Amt.inv lazyRun wf) pd) (by omega) ?_
  rintro u ⟨_,h⟩ cost calls _ ⟨⟨⟨rows,stack,tab,hbuf,rad,mem,atTree,lc,rc,el,er,eq,fee,exit⟩,
    good⟩,distinct⟩
  dsimp only at *
  have ready : LazyReady pc d ends m n l r s u h :=
    ⟨rows,stack,tab,hbuf,rad,mem,atTree,lc,rc,el,er,good.l,good.r,good.q,
      distinct.2.1,distinct.2.2,exit⟩
  have cl := tot_hard el
  have cr := tot_hard er
  have recover (why : h.q = [] ∨ (h.l.twins || h.r.twins) = true) :
      Amt im u (fallback c m l r h) (K+512-cost) fun t z _ extra =>
        done t z ∧ calls+extra ≤ l.hardAt+r.hardAt :=
    (batch u h ready why).mono (by omega) fun _ _ _ _ _ a => ⟨a.1,by have := a.2; omega⟩
  cases hq : h.q with
  | nil => exact recover (.inl hq)
  | cons p q =>
    cases twin : h.l.twins || h.r.twins with
    | true => exact recover (.inr twin)
    | false =>
      obtain ⟨t,j,k,run,price,res⟩ := accept u h p q ready hq twin
      refine (Amt.steps (k1 := k) (K := 0) run (steps_bound run) le_rfl
        (Amt.pure ?_)).mono (by omega) (fun _ _ _ _ _ result => result)
      exact ⟨res,by omega⟩

/-- Yukon K18 L1: kept name; x1 is whatever it is. -/
theorem top_spec_tree (treeNo : Nat) {d : Plan} {ends : List (List Node)} {n K : Nat} {l r : Tr}
    (walk : CodeAt im pc walkBody) (back : LoopBack im pc)
    (shape : htShape 3 = .join m n l r) (valid : d.Valid)
    (descs : Descriptors d s ends) (enter : s.pc = pc)
    (root : s.getReg .x8 = 1) (row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1))
    (base : s.getReg .x18 = 0x40000) (hash : s.getReg .x22 = 0x1000)
    (radix : s.getReg .x23 = 135) (sp : 0xf91000 ≤ (s.getReg .x2).toNat)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeNo) (z6 : s.getMem 0x1030 = 0) (z7 : s.getMem 0x1038 = 0)
    (init : Packed.TreeAt d s (.join m n l r) 1 (.join [] (PSt.init l) (PSt.init r) 0 []))
    (room : 192*(l.hardAt+r.hardAt) ≤ K)
    (done : MachineState → Option (VT × VT) → Prop)
    (accept : ∀ u h p q, LazyReady pc d ends m n l r s u h → h.q = p::q →
      (h.l.twins || h.r.twins) = false →
      ∃ t j k, Steps im u j k t ∧ k+192*(tot h.l+tot h.r) ≤ K ∧
        done t (some (h.l.pick p.1,h.r.pick p.2)))
    (batch : ∀ u h, LazyReady pc d ends m n l r s u h →
      (h.q = [] ∨ (h.l.twins || h.r.twins) = true) →
      Amt im u (fallback (htCtx 3 treeNo ends) m l r h) (K-192*(tot h.l+tot h.r)) fun t z _ calls =>
        done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt) :
    Amt im s (searchP (htCtx 3 treeNo ends) (htShape 3) (htHeight 3)) (K+512) fun t z _ calls =>
      done t z ∧ calls ≤ l.hardAt+r.hardAt :=
  top_spec_treeW treeNo (walk_w walk (s.getReg .x1)) back shape valid descs enter root row base hash radix
    sp rfl tree z6 z7 init room done accept batch

theorem top_spec {d : Plan} {ends : List (List Node)} {n K : Nat} {l r : Tr}
    (walk : CodeAt im pc walkBody) (back : LoopBack im pc)
    (shape : htShape 3 = .join m n l r) (valid : d.Valid)
    (descs : Descriptors d s ends) (enter : s.pc = pc)
    (root : s.getReg .x8 = 1) (row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1))
    (base : s.getReg .x18 = 0x40000) (hash : s.getReg .x22 = 0x1000)
    (radix : s.getReg .x23 = 135) (sp : 0xf91000 ≤ (s.getReg .x2).toNat)
    (tree : s.getMem 0x1008 = 0) (z6 : s.getMem 0x1030 = 0) (z7 : s.getMem 0x1038 = 0)
    (init : Packed.TreeAt d s (.join m n l r) 1 (.join [] (PSt.init l) (PSt.init r) 0 []))
    (room : 192*(l.hardAt+r.hardAt) ≤ K)
    (done : MachineState → Option (VT × VT) → Prop)
    (accept : ∀ u h p q, LazyReady pc d ends m n l r s u h → h.q = p::q →
      (h.l.twins || h.r.twins) = false →
      ∃ t j k, Steps im u j k t ∧ k+192*(tot h.l+tot h.r) ≤ K ∧
        done t (some (h.l.pick p.1,h.r.pick p.2)))
    (batch : ∀ u h, LazyReady pc d ends m n l r s u h →
      (h.q = [] ∨ (h.l.twins || h.r.twins) = true) →
      Amt im u (fallback (htCtx 3 0 ends) m l r h) (K-192*(tot h.l+tot h.r)) fun t z _ calls =>
        done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt) :
    Amt im s (searchP (htCtx 3 0 ends) (htShape 3) (htHeight 3)) (K+512) fun t z _ calls =>
      done t z ∧ calls ≤ l.hardAt+r.hardAt :=
  top_spec_tree 0 walk back shape valid descs enter root row base hash radix sp tree z6 z7 init
    room done accept batch

end ShrincsGolfCandidate.S2769.Machine.Sr.Top

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme
open Packed

variable {im : Image} {pc : Word} {s : MachineState}

theorem stored_values (tip : Bool) (es : List PEnt) :
    (es.mapIdx (record tip)).map PEnt.v = es.map PEnt.v := by
  apply List.ext_getElem
  · simp
  · intros; simp [record]

theorem stored_lone (tip : Bool) (es : List PEnt) (L : List Nat) :
    loneP (es.mapIdx (record tip)) L = loneP es L := by
  have eq (j : Nat) : ((es.mapIdx (record tip)).getD j default).v = (es.getD j default).v := by
    by_cases hj : j < es.length
    · simp [List.getD_eq_getElem?_getD,hj,record]
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  simp only [loneP,stored_values,eq]

theorem stored_sort_run (tip : Bool) {scan : Word} (sortCode : CodeAt im pc CODE_sort)
    (scanCode : CodeAt im scan batchUsableCode) {s : MachineState}
    {a c src out eb : Nat} {es : List PEnt} (L : List Nat)
    (sortLayout : Geo a c eb es.length) (scanLayout : UsableLayout src out eb L.length es.length)
    (srcA : src+8*L.length ≤ a ∨ a+8*es.length ≤ src)
    (srcC : src+8*L.length ≤ c ∨ c+8*es.length ≤ src)
    (small : es.length < 65536) (distinct : L.Nodup) (valid : ∀ j ∈ L, j < es.length)
    (hp : s.pc = pc) (returnPC : s.getReg .x1 &&& ~~~1#64 = scan)
    (n : s.getReg .x25 = BitVec.ofNat 64 es.length)
    (tmpA : s.getReg .x10 = BitVec.ofNat 64 a) (tmpC : s.getReg .x11 = BitVec.ofNat 64 c)
    (sortSlab : s.getReg .x13 = BitVec.ofNat 64 eb) (flag : s.getReg .x17 = 0)
    (ents : EntsAt s eb (es.mapIdx (record tip))) (marks : ∀ j < es.length, ¬ Twin es j → fld 48 s eb j = 0)
    (last : s.getReg .x22 = BitVec.ofNat 64 (src+8*L.length))
    (base : s.getReg .x23 = BitVec.ofNat 64 src) (slab : s.getReg .x21 = BitVec.ofNat 64 eb)
    (dst : s.getReg .x20 = BitVec.ofNat 64 out) (empty : s.getReg .x24 = 0)
    (indices : ∀ k (hk : k < L.length),
      s.getMem (BitVec.ofNat 64 (src+8*k)) = BitVec.ofNat 64 L[k]) :
    let U := loneP es L
    ∃ t k, Steps im s k k t ∧
      k ≤ Nat.clog 2 es.length * (16 * es.length + 21) + 36 * es.length + 4 +
        10 * L.length + 5 * U.length ∧ t.pc = scan+60 ∧
      t.getReg .x17 = (if (es.map PEnt.v).Nodup then 0#64 else 1#64) ∧
      t.getReg .x24 = BitVec.ofNat 64 (hd1 U) ∧
      t.getReg .x20 = BitVec.ofNat 64 (out+2*U.length) ∧
      EntsAt t eb (es.mapIdx (record tip)) ∧ (∀ j ∈ U, fld 48 t eb j = 0) ∧ Chain 32 t eb U ∧
      RegsPreserved (leafClob ++ [.x20,.x22,.x24]) s t ∧
      MemEqOutside [(a,a+8*es.length),(c,c+8*es.length),(out,out+2*L.length+8),(eb,eb+24*es.length)] s t ∧
      ∀ i < U.length, (t.getHalfword (BitVec.ofNat 64 (out+2*i))).toNat = U.reverse.getD i 0+1 := by
  classical
  let F := es.mapIdx (record tip)
  have len : F.length = es.length := by simp [F]
  have values : F.map PEnt.v = es.map PEnt.v := stored_values tip es
  have free : ∀ j < F.length, ¬ Twin F j → fld 48 s eb j = 0 := by
    intro j hj h
    rw [len] at hj
    apply marks j hj
    simpa [Twin,values,F,List.getD_eq_getElem?_getD,hj,record,stored_values] using h
  obtain ⟨t,k,run,price,exit,flag',head,last',data,zero,chain,regs,mem,ix⟩ :=
    batch_sort_usable_run sortCode scanCode (es := F) L (by rwa [len]) (by rwa [len])
      (by rwa [len]) (by rwa [len]) (by rwa [len]) distinct (by rwa [len])
      hp returnPC (by rwa [len]) tmpA tmpC sortSlab flag ents free last base slab dst empty indices
  have select : (if ∃ j < F.length, Twin F j then 1#64 else 0#64) =
      (if (es.map PEnt.v).Nodup then 0#64 else 1#64) := by
    rw [← values]
    split
    · next h =>
      obtain ⟨j,hj,twin⟩ := h
      rw [if_neg (fun f => (nodup_iff F).mp f j hj twin)]
    · next h => rw [if_pos ((nodup_iff F).mpr fun j hj twin => h ⟨j,hj,twin⟩)]
  rw [select] at flag'
  have keep : loneP F L = loneP es L := stored_lone tip es L
  simp only [keep,len] at price head last' zero chain mem ix
  exact ⟨t,k,run,price,exit,flag',head,last',data,zero,chain,regs,mem,ix⟩

theorem RootExit.data {d : Plan} {m start : Nat} {l r : PSt} {L R : List Nat} {t : MachineState}
    (input : RootInputAt pc d m start l r L R s) (out : RootExit pc d m l r L R s t) :
    EntsAt t (d.entry 2) (l.es.mapIdx (record false)) ∧
    EntsAt t (d.entry 3) (r.es.mapIdx (record false)) := by
  have left := input.leftEnd
  have right := input.rightEnd
  constructor
  · refine input.leftData.congr ?_
    intro a _ ha
    rw [List.length_mapIdx] at ha
    apply out.2.1
    intro range hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> left <;> exact
      lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · intro j hj
    have h := input.rightData j hj
    rw [List.length_mapIdx] at hj
    obtain ⟨v0,v1,fields,_⟩ := out.2.2.1 j hj
    simp only [EntAt,Val,v0,v1,fields]
    exact h

open ShrincsGolfCandidate.S2795.Machine.MemPreds

def Selected (s : MachineState) (heap : Word) (ranges : List (Nat × Nat))
    (t : MachineState) (r : Option (VT × VT)) : Prop :=
  Ret s t callerClob ranges ∧ match r with
    | none => t.getReg .x10 = 0#64
    | some p => t.getReg .x10 = 1#64 ∧ VTAt t heap p.1 2 ∧ VTAt t heap p.2 3

theorem search_run {ctx : Ctx} {tr : Tr} {height : Nat} {heap : Word} {ranges : List (Nat × Nat)}
    {m n K cyc : Nat} {l r : Tr}
    (plain : Signer.Plain ctx) (shape : tr = .join m n l r) (room : K ≤ cyc)
    (run : Amt im s (searchP ctx tr height) K fun t z _ calls =>
      Selected s heap ranges t z ∧ calls ≤ l.hardAt+r.hardAt) :
    SimRun im s (searchP ctx tr height)
      (cyc + tr.hard) fun t z c =>
      Ret s t callerClob ranges ∧ Cost c cyc tr.hard ∧
      match z with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap tr p := by
  have fits := fit_search ctx plain tr height
  have calls : tr.hard = l.hardAt+r.hardAt := by rw [shape]; rfl
  have sim := SimRun.inv (run.run (B := tr.hard) fun _ _ _ _ h => le_trans h.2 calls.ge) fits
  refine sim.conseq (by omega) ?_
  rintro t z c ⟨⟨⟨k,b,_,⟨ret,ok⟩,_⟩,cost⟩,fit⟩ _
  refine ⟨ret,⟨by have := cost.1; omega, cost.2⟩,?_⟩
  cases z with
  | none => exact ok
  | some p => exact ⟨ok.1,fit p rfl,ok.2.1,ok.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
