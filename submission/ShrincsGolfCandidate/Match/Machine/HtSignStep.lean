import ShrincsGolfCandidate.Match.Machine.SparsePad
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.HtS
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
abbrev lfN (l lf : Nat) : Nat := 2 ^ (htHeight l - shallow l lf) + leafIdx l lf
def walk : Nat → List Bool → Nat
  | i, [] => i
  | i, b :: bs => walk (2 * i + b.toNat) bs
def Ends : Tr → List Bool → Bool
  | .tip _, bs => bs.isEmpty
  | .join _ _ _ _, [] => false
  | .join _ _ a c, b :: bs => Ends (if b then c else a) bs
theorem walk_div (bs : List Bool) : ∀ i, walk i bs / 2 ^ bs.length = i := by
  induction bs with
  | nil => intro i; simp [walk]
  | cons b bs ih =>
    intro i
    rw [walk, List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
theorem xor_one (i : Nat) : (2 * i) ^^^ 1 = 2 * i + 1 ∧ (2 * i + 1) ^^^ 1 = 2 * i := by
  constructor
  · rw [Nat.xor_one_of_even (even_two_mul i)]
  · rw [Nat.xor_one_of_odd (odd_two_mul_add_one i)]; rfl
structure PathAt (s : MachineState) (heap : Word) (e : Nat) (n : Nat) (o : List Node × Nat) : Prop where
  len : o.1.length = n
  mer : ∀ x ∈ o.1, InMerkle x
  sib : ∀ j < n, NodeAt s (heap + BitVec.ofNat 64 (32 * (e / 2 ^ j ^^^ 1))) (o.1.getD j 0)
  non : s.getMem (heap + BitVec.ofNat 64 (32 * e + 24)) = BitVec.ofNat 64 o.2
theorem fit_val : ∀ {tr : Tr} {x : VT}, Fit tr x → InMerkle x.val
  | .tip _, .low _ _ _, h => h.1
  | .join _ _ _ _, .up _ _ _ _, h => h.1
theorem vt_val {s : MachineState} {heap : Word} {i : Nat} : ∀ {x : VT}, VTAt s heap x i → NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val
  | .low _ _ _, h => h.1
  | .up _ _ _ _, h => h.1
theorem PathAt.snoc {s : MachineState} {heap : Word} {i : Nat} {b : Bool} {bs : List Bool} {o : List Node × Nat} {v : Node}
    (h : PathAt s heap (walk (2 * i + b.toNat) bs) bs.length o) (hv : NodeAt s (heap + BitVec.ofNat 64 (32 * (2 * i + (!b).toNat))) v) (hk : InMerkle v) :
    PathAt s heap (walk i (b :: bs)) (b :: bs).length (o.1 ++ [v], o.2) := by
  refine ⟨by simp [h.len], fun x hx => ?_, fun j hj => ?_, h.non⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.mer x hx
    · rw [List.mem_singleton.1 hx]; exact hk
  rw [List.length_cons] at hj
  rcases Nat.lt_or_ge j bs.length with hj' | hj'
  · rw [List.getD_append _ _ _ _ (by rw [h.len]; exact hj')]; exact h.sib j hj'
  · obtain rfl : j = bs.length := by omega
    rw [walk, walk_div, List.getD_append_right _ _ _ _ (by rw [h.len]), h.len, Nat.sub_self, List.getD_cons_zero]
    have := xor_one i
    cases b
    · rw [Bool.toNat_false, Nat.add_zero, this.1]; exact hv
    · rw [Bool.toNat_true, this.2]; exact hv
theorem path_at {s : MachineState} {heap : Word} : ∀ (x : VT) (tr : Tr) (i : Nat) (bs : List Bool), Fit tr x → Ends tr bs = true → VTAt s heap x i →
    PathAt s heap (walk i bs) bs.length (x.path bs)
  | .low v n _, .tip r, i, [], _, _, h => ⟨rfl, fun x hx => absurd hx List.not_mem_nil, fun j hj => absurd hj (Nat.not_lt_zero j), h.2⟩
  | .low v n _, .tip r, i, b :: bs, _, he, _ => by simp [Ends] at he
  | .low v n _, .join _ _ _ _, i, bs, hf, _, _ => hf.elim
  | .up v x y _, .tip r, i, bs, hf, _, _ => hf.elim
  | .up v x y _, .join _ _ a c, i, [], _, he, _ => by simp [Ends] at he
  | .up v x y _, .join _ _ a c, i, false :: bs, hf, he, h => PathAt.snoc (path_at x a (2 * i) bs hf.2.1 he h.2.1) (vt_val h.2.2) (fit_val hf.2.2)
  | .up v x y _, .join _ _ a c, i, true :: bs, hf, he, h => PathAt.snoc (path_at y c (2 * i + 1) bs hf.2.2 he h.2.2) (vt_val h.2.1) (fit_val hf.2.1)
theorem open_at {s : MachineState} {heap : Word} {tr : Tr} {p : VT × VT} {bs : List Bool} (h : PairAt s heap tr p) (he : Ends tr bs = true) (hb : bs ≠ []) :
    PathAt s heap (walk 1 bs) bs.length (openPair p bs) := by
  obtain ⟨hf, h1, h2⟩ := h
  cases tr with
  | tip r => exact hf.elim
  | join _ _ a c =>
    match bs, hb, he with
    | false :: bs, _, he => exact PathAt.snoc (i := 1) (b := false) (path_at p.1 a 2 bs hf.1 he h1) (vt_val h2) (fit_val hf.2)
    | true :: bs, _, he => exact PathAt.snoc (i := 1) (b := true) (path_at p.2 c 3 bs hf.2 he h2) (vt_val h1) (fit_val hf.1)
theorem route_ok : ∀ l < 4, ∀ lf < htN l, Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf ∧ (leafRoute l lf).length = pathLen l lf := by
  have blocks : ∀ l < 4, ∀ i < 8, ∀ j < min 128 (htN l - 128 * i),
      let lf := 128 * i + j
      Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf ∧
        (leafRoute l lf).length = pathLen l lf := by
    intro l hl i hi
    interval_cases l <;> interval_cases i <;> decide +kernel
  intro l hl lf hf
  have hn : ∀ k < 4, htN k ≤ 1024 := by decide
  have := hn l hl
  have h := blocks l hl (lf / 128) (by omega) (lf % 128) (by omega)
  rwa [Nat.div_add_mod] at h
theorem leaf_bound (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l := by
  interval_cases l
  · exact p.lf0.isLt
  · exact p.lf1.isLt
  · exact p.lf2.isLt
  · exact p.lf3.isLt
theorem sibling_mem {l : Nat} {s : MachineState} {heap : Word} {q : VT × VT}
    (p : HTPos) (hl : l < 4) (h : PairAt s heap (htShape l) q) :
    NodeAt s (heap + BitVec.ofNat 64 (32 * (lfN l (p.leafAt l) ^^^ 1))) (sibling p l q) ∧
    InMerkle (sibling p l q) := by
  have hlf := leaf_bound p hl
  obtain ⟨he,hw,len⟩ := route_ok l hl _ hlf
  have pos : 0 < (leafRoute l (p.leafAt l)).length := by
    rw [len,pathLen]; have : 9 ≤ htHeight l := by interval_cases l <;> decide
    unfold shallow; split <;> omega
  have H := open_at h he (by rintro e; simp [e] at pos)
  rw [hw] at H
  refine ⟨by simpa only [sibling,authPath,pow_zero,Nat.div_one] using H.sib 0 pos, H.mer _ ?_⟩
  unfold sibling authPath
  rw [List.getD_eq_getElem _ _ (by rw [H.len]; exact pos)]
  exact List.getElem_mem _
end ShrincsGolfCandidate.S2769.Machine.HtS
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 Node)
open Ntt.Pass (w)
open HtS (lfN)
open Fold91 (split_code)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
def parent (l : Fin 4) : List (BitVec 32) :=
  [0x0001a2b7,
   ![0x0542b423,0x0542b823,0x0542bc23,0x0742b023] l,
   ![0x00020537,0x00018537,0x00008537,0x00020537] l,
   ![0x00050513,0x10050513,0x20050513,0x00050513] l,
   ![0x40aa0533,0x40aa0533,0x40aa0533,0x00000013] l]
shrincs_block parent0 := symRun {} (parent 0) 0x1000#64 5
shrincs_block parent1 := symRun {} (parent 1) 0x1000#64 5
shrincs_block parent2 := symRun {} (parent 2) 0x1000#64 5
shrincs_block parent3 := symRun {} (parent 3) 0x1000#64 5
def index (l : Fin 4) : List (BitVec 32) :=
  [0x000012b7,
   ![0x0e82b303,0x0f02b303,0x0f82b303,0x1002b303] l,
   ![0x20033393,0x3c033393,0x20033393,0x13833393] l,
   ![0x20000293,0x3e000293,0x20000293,0x19c00293] l,
   0x025383b3,
   ![0x00038393,0x02038393,0x00038393,0x06438393] l,
   0x00730333,
   0x00134313,
   0x00531313,
   0x00650533]
shrincs_block index0 := symRun {} (index 0) 0x1000#64 10
shrincs_block index1 := symRun {} (index 1) 0x1000#64 10
shrincs_block index2 := symRun {} (index 2) 0x1000#64 10
shrincs_block index3 := symRun {} (index 3) 0x1000#64 10
def limbs (l : Fin 4) : List (BitVec 32) :=
  [0x00053683,
   0x00853703,
   ![0x0000b337,0x0000e337,0x0000b337,0x0000d337] l,
   ![0x7e030313,0xdb730313,0x7e030313,0x76330313] l,
   ![0x000053b7,0x0000a3b7,0x000053b7,0x0000a3b7] l,
   ![0x94038393,0x0fe38393,0x94038393,0x30138393] l]
shrincs_block limbs0 := symRun {} (limbs 0) 0x1000#64 6
shrincs_block limbs1 := symRun {} (limbs 1) 0x1000#64 6
shrincs_block limbs2 := symRun {} (limbs 2) 0x1000#64 6
shrincs_block limbs3 := symRun {} (limbs 3) 0x1000#64 6
def save : List (BitVec 32) := [0x0001a2b7,0x02e2bc23]
shrincs_block saveBlock := symRun {} save 0x1000#64 2
def code (l : Fin 4) := parent l ++ (index l ++ (limbs l ++ (Sr.residueCode ++ save)))
def slot (l : Fin 4) := w (0x1a048+8*l.val)
def base (l : Fin 4) (i : Nat) := if l.val = 3 then 0x20000 else Retry.heap l i
variable {l : Fin 4} {im : Image} {pc : Word} {s t : MachineState} {gd : PairedVerify.Item}
    {i : Nat} {q : VT × VT}
theorem address (l : Fin 4) (lf : Nat) (hl : lf < htN l) :
    let offset : Word := w (2^htHeight l - htN l)
    let ix := w lf + ((if (w lf).ult (w (htDeep l)) then 1#64 else 0#64) * w (htN l) + offset)
    ((ix ^^^ 1#64) <<< 5) = w (32 * (lfN l lf ^^^ 1)) := by
  have cap : htN l ≤ 1024 ∧ htDeep l ≤ 1024 ∧ 2^htHeight l ≤ 1024 := by fin_cases l <;> decide
  dsimp only
  have ix : w lf + ((if (w lf).ult (w (htDeep l)) then 1#64 else 0#64) * w (htN l) +
      w (2^htHeight l - htN l)) = w (lfN l lf) := by
    rw [BitVec.ult,show (w lf).toNat = lf from bv_ofNat_toNat_of_lt (by omega),
      show (w (htDeep l)).toNat = htDeep l from bv_ofNat_toNat_of_lt (by omega)]
    simp only [decide_eq_true_eq]
    by_cases h : lf < htDeep l
    · rw [if_pos h,BitVec.one_mul,w,w,w,w,bv_ofNat_add,bv_ofNat_add]
      congr 1
      unfold lfN shallow leafIdx
      rw [if_neg (by omega),if_neg (by omega)]
      fin_cases l <;> simp [htHeight,htN] <;> omega
    · rw [if_neg h,BitVec.zero_mul,BitVec.zero_add,w,w,w,bv_ofNat_add]
      congr 1
      unfold lfN shallow leafIdx
      rw [if_pos (by omega),if_pos (by omega)]
      fin_cases l <;> simp [htHeight,htN,htDeep] at * <;> omega
  rw [ix]
  have lt : lfN l lf < 2048 := by
    unfold lfN shallow leafIdx
    split <;> fin_cases l <;> simp [htHeight,htN,htDeep] at * <;> omega
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_shiftLeft,BitVec.toNat_xor,bv_ofNat_toNat_of_lt (by omega : lfN l lf < 2^64),
    show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega
theorem parent_run (hc : CodeAt im pc (parent l)) (hp : s.pc = pc)
    (hi : i < 26) (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+20 ∧ t.getReg .x10 = w (base l i) ∧
      t.getMem (slot l) = s.getReg .x20 ∧ ∀ a, a ≠ slot l → t.getMem a = s.getMem a := by
  have sub (ne : l.val ≠ 3) : s.getReg .x20 - w (Retry.recordAt l 0 - Retry.heap l 0) =
      w (base l i) := by
    rw [key ne,base,if_neg ne,w,w,w]
    unfold Retry.recordAt Retry.heap Retry.base SFit.retry
    rw [bv_ofNat_sub (by split_ifs <;> omega) (by omega)]
    congr 1
    split_ifs <;> omega
  simp only [BitVec.sub_eq_add_neg] at sub
  fin_cases l
  · exact ⟨_,symRun_reloc parent0 rfl hc s hp (by simp only [Result.obligs,parent0.res,Oblig.all]),
      bv_reloc_pc0 pc 20,sub (by decide),rfl,fun a h => by
        simp [SymState.toState_getMem,parent0.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a048#64 from h]⟩
  · exact ⟨_,symRun_reloc parent1 rfl hc s hp (by simp only [Result.obligs,parent1.res,Oblig.all]),
      bv_reloc_pc0 pc 20,sub (by decide),rfl,fun a h => by
        simp [SymState.toState_getMem,parent1.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a050#64 from h]⟩
  · exact ⟨_,symRun_reloc parent2 rfl hc s hp (by simp only [Result.obligs,parent2.res,Oblig.all]),
      bv_reloc_pc0 pc 20,sub (by decide),rfl,fun a h => by
        simp [SymState.toState_getMem,parent2.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a058#64 from h]⟩
  · exact ⟨_,symRun_reloc parent3 rfl hc s hp (by simp only [Result.obligs,parent3.res,Oblig.all]),
      bv_reloc_pc0 pc 20,rfl,rfl,fun a h => by
        simp [SymState.toState_getMem,parent3.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a060#64 from h]⟩
def addr (l : Fin 4) (i lf : Nat) := w (base l i) + w (32 * (lfN l lf ^^^ 1))
theorem index_run (hc : CodeAt im pc (index l)) (hp : s.pc = pc)
    (ptr : s.getReg .x10 = w (base l i)) {lf : Nat} (hl : lf < htN l)
    (leaf : s.getMem (0x10e0 + w (8+8*l.val)) = w lf) :
    ∃ t, Steps im s 10 13 t ∧ t.pc = pc+40 ∧ t.getReg .x10 = addr l i lf ∧
      ∀ a, t.getMem a = s.getMem a := by
  have eq := address l lf hl
  let v := s.getMem (0x10e0 + w (8+8*l.val))
  have dest : s.getReg .x10 + (((v + ((if v.ult (w (htDeep l)) then 1#64 else 0#64) *
      w (htN l) + w (2^htHeight l - htN l))) ^^^ 1#64) <<< 5) = addr l i lf := by
    unfold v
    rw [leaf,eq,ptr]; rfl
  rw [← BitVec.add_assoc v] at dest
  unfold v at dest
  fin_cases l <;> dsimp only at dest
  · exact ⟨_,symRun_reloc index0 rfl hc s hp (by simp only [Result.obligs,index0.res,Oblig.all]),
      bv_reloc_pc0 pc 40,by rw [show w (2^htHeight 0 - htN 0) = 0#64 from rfl,BitVec.add_zero] at dest; exact dest,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc index1 rfl hc s hp (by simp only [Result.obligs,index1.res,Oblig.all]),
      bv_reloc_pc0 pc 40,dest,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc index2 rfl hc s hp (by simp only [Result.obligs,index2.res,Oblig.all]),
      bv_reloc_pc0 pc 40,by rw [show w (2^htHeight 2 - htN 2) = 0#64 from rfl,BitVec.add_zero] at dest; exact dest,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc index3 rfl hc s hp (by simp only [Result.obligs,index3.res,Oblig.all]),
      bv_reloc_pc0 pc 40,dest,fun _ => rfl⟩
theorem room (l : Fin 4) {i lf : Nat} (hi : i < 26) (hl : lf < htN l) :
    let a := base l i + 32 * (lfN l lf ^^^ 1)
    0x20000 ≤ a ∧ a+16 ≤ MEMORY_BYTES ∧ a % 8 = 0 := by
  have lt : lfN l lf < 2048 := by
    unfold lfN shallow leafIdx
    split <;> fin_cases l <;> simp [htHeight,htN,htDeep] at * <;> omega
  have x := Nat.xor_lt_two_pow (n := 11) lt (by decide : 1 < 2^11)
  dsimp only
  unfold base Retry.heap Retry.base SFit.retry MEMORY_BYTES
  split_ifs <;> omega
theorem limbs_run (hc : CodeAt im pc (limbs l)) (hp : s.pc = pc)
    {lf : Nat} (hi : i < 26) (hl : lf < htN l) (ptr : s.getReg .x10 = addr l i lf)
    {v : Node} (lo : s.getMem (addr l i lf) = nodeLo0 v)
    (high : s.getMem (addr l i lf+8) = nodeLo1 v) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc+24 ∧ t.getReg .x13 = nodeLo0 v ∧
      t.getReg .x14 = nodeLo1 v ∧ (t.getReg .x6).toNat = htCarryT l ∧
      (t.getReg .x7).toNat = 2^64 % htCarryT l ∧ ∀ a, t.getMem a = s.getMem a := by
  have ok : accessValid (s.getReg .x10) 8 = true ∧ accessValid (s.getReg .x10+8) 8 = true := by
    have := room l hi hl
    rw [ptr,addr,w,w,bv_ofNat_add,show (8 : Word) = w 8 from rfl,w,bv_ofNat_add]
    constructor <;> apply accessValid_of_align8 <;> omega
  rw [← ptr] at lo high
  have const : (w (htCarryT l)).toNat = htCarryT l ∧ (w (2^64 % htCarryT l)).toNat = 2^64 % htCarryT l := by fin_cases l <;> decide
  fin_cases l
  · exact ⟨_,symRun_reloc limbs0 rfl hc s hp (by
        simp only [Result.obligs,limbs0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]; exact ok.symm),
      bv_reloc_pc0 pc 24,(by simp only [SymState.toState_getReg,limbs0.res,RegFile.get,E.eval]; exact lo),high,const.1,const.2,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc limbs1 rfl hc s hp (by
        simp only [Result.obligs,limbs1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]; exact ok.symm),
      bv_reloc_pc0 pc 24,(by simp only [SymState.toState_getReg,limbs1.res,RegFile.get,E.eval]; exact lo),high,const.1,const.2,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc limbs2 rfl hc s hp (by
        simp only [Result.obligs,limbs2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]; exact ok.symm),
      bv_reloc_pc0 pc 24,(by simp only [SymState.toState_getReg,limbs2.res,RegFile.get,E.eval]; exact lo),high,const.1,const.2,fun _ => rfl⟩
  · exact ⟨_,symRun_reloc limbs3 rfl hc s hp (by
        simp only [Result.obligs,limbs3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero]; exact ok.symm),
      bv_reloc_pc0 pc 24,(by simp only [SymState.toState_getReg,limbs3.res,RegFile.get,E.eval]; exact lo),high,const.1,const.2,fun _ => rfl⟩
theorem save_run (hc : CodeAt im pc save) (hp : s.pc = pc) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ t.getMem 0x1a038 = s.getReg .x14 ∧
      ∀ a, a ≠ 0x1a038 → t.getMem a = s.getMem a := by
  exact ⟨_,symRun_reloc saveBlock rfl hc s hp (by simp only [Result.obligs,saveBlock.res,Oblig.all]),
    bv_reloc_pc0 pc 8,rfl,fun a h => by
      simp [SymState.toState_getMem,saveBlock.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a038#64 from h]⟩
theorem length (l : Fin 4) : (code l).length = 28 := by fin_cases l <;> rfl
theorem run (hc : CodeAt im pc (code l)) (hp : s.pc = pc)
    (hi : i < 26) (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i))
    (pair : PairAt s (w (base l i)) (htShape l) q) (dg : Mid.DigMem s gd) :
    ∃ t, Steps im s 28 43 t ∧ t.pc = pc+112 ∧
      t.getMem 0x1a038 = w (auth0Strip l (sibling gd.pos l q)).2 ∧
      t.getMem (slot l) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot l → t.getMem a = s.getMem a := by
  obtain ⟨p,r⟩ := split_code hc
  change CodeAt im (pc+20) _ at r
  obtain ⟨idx,r⟩ := split_code r
  change CodeAt im (pc+20+40) _ at r
  obtain ⟨limb,r⟩ := split_code r
  change CodeAt im (pc+20+40+24) _ at r
  obtain ⟨rd,sv⟩ := split_code r
  have lf := HtS.leaf_bound gd.pos l.isLt
  have slotBound : 0x1a048 ≤ (slot l).toNat ∧ (slot l).toNat ≤ 0x1a060 := by
    fin_cases l <;> decide
  obtain ⟨a,sa,pa,ptr,spill,ma⟩ := parent_run p hp hi key
  obtain ⟨b,ab,pb,bptr,mb⟩ := index_run idx pa ptr lf ((ma _ (by fin_cases l <;> decide)).trans
    (dg.leaf l l.isLt))
  obtain ⟨sib,hv⟩ := HtS.sibling_mem gd.pos l.isLt pair
  have sep := room l hi lf
  have away (k : Nat) (hk : k ≤ 8) :
      addr l i (gd.pos.leafAt l) + w k ≠ slot l := by
    unfold addr w
    unfold Ne
    rw [bv_ofNat_add,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt
      (by unfold MEMORY_BYTES at sep; omega)]
    omega
  obtain ⟨c,bc,pc',lo,high,hd,hk,mc⟩ := limbs_run limb pb hi lf bptr
    ((mb _).trans ((ma _ (by simpa using away 0 (by decide))).trans sib.1))
    ((mb _).trans ((ma _ (away 8 le_rfl)).trans sib.2.1))
  have cap : 0 < htCarryT l ∧ htCarryT l ≤ 2^20 := by fin_cases l <;> decide
  obtain ⟨d,cd,pd,val,_,md⟩ := Sr.residue_run rd c pc' _ _ cap.1 cap.2 (.inl hv) lo high hd hk
  obtain ⟨t,dt,pt,carry,mt⟩ := save_run sv pd
  refine ⟨_,(((sa.trans ab).trans bc).trans cd).trans dt,?_,?_,?_,?_⟩
  · change t.pc = pc+20+40+24+20+8 at pt
    simp only [BitVec.add_assoc] at pt
    exact pt
  · rw [carry,← BitVec.toNat_inj,val,w,bv_ofNat_toNat_of_lt (by
      exact lt_of_lt_of_le (Nat.mod_lt _ cap.1) (by omega))]
    rfl
  · rw [mt _ (by fin_cases l <;> decide),md,mc,mb,spill]
  · intro x hx hy
    rw [mt _ hx,md,mc,mb,ma _ hy]
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open Ntt.Pass (w)
open Starts (Parts)
open Fold91 (split_code)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
def start (l : Fin 3) : Word := ![0x4e38,0x4c50,0x4a68] l
def parent (l : Fin 3) : Fin 4 := ⟨l.val+1,by omega⟩
def entry (l : Fin 3) := start l + 156
def exit (l : Fin 3) : BitVec 32 := ![0x6a80106f,0x43c0106f,0x1d00106f] l
def go (l : Fin 3) : BitVec 32 := ![0x8ddfe06f,0xb49fe06f,0xdb5fe06f] l
def hit (l : Fin 3) : BitVec 32 := if l.val = 0 then 0x4340006f else 0x0080006f
def miss (l : Fin 3) : BitVec 32 := ![0x951ff06f,0xb55ff06f,0xd55ff06f] l
def next (l : Fin 3) : Word := ![0x544c,0x4e38,0x4c50] l
def setup (l : Fin 3) : List (BitVec 32) :=
  [0x0001a2b7,![0x00005337,0x00005337,0x00005337] l,
   ![0xf9030313,0xda830313,0xbc030313] l,0x0462b023,0x00fd81b7,0x94018193,0x00fa0137,
   0x00001337,0x0e033903,![0x00995913,0x01395913,0x01c95913] l]
def code (l : Fin 3) := Carry.code (parent l) ++ (setup l ++ ([go l] ++
    (Store.stage l ++ ([hit l] ++ [miss l]))))
theorem length (l : Fin 3) : (code l).length = 122 := by
  simp only [code,List.length_append,Carry.length,(Store.lengths l).1]
  rfl
shrincs_block setup0 := symRun {} (setup 0) 0x1000#64 10
shrincs_block setup1 := symRun {} (setup 1) 0x1000#64 10
shrincs_block setup2 := symRun {} (setup 2) 0x1000#64 10
variable {l : Fin 3} {p : Parts} {s t : MachineState} {gd : PairedVerify.Item}
    {cache : PrefixCache} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel i j n : Nat} {q : VT × VT}
def frame (l : Fin 3) : List (Nat × Nat) :=
  [(0x1a038,0x1a048),(0x1a048+8*(l.val+1),0x1a050+8*(l.val+1))]
def endPC (l : Fin 3) (y : Store.Answer) : Word :=
  if y.isSome then next l else Resume.exitPC 0x45cc (l.val+1)
def budget (l : Fin 3) := 39 + Store.budget l + 1
def charge (l : Fin 3) := SFit.fresh l + Sr.UO.Retry.Lower.price (Winner.layer l) + 55
def result (l : Fin 3) (gd : PairedVerify.Item) (j : Nat) (cache : PrefixCache)
    (t : MachineState) : Store.Answer → Prop
  | none => t.pc = Resume.exitPC 0x45cc (l.val+1) ∧ Resume.Pending t j cache
  | some (win,active,c) =>
    t.pc = next l ∧ Resume.Pending t j c ∧ (∀ k < l.val, (Retry.wins k c.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (Retry.recordAt l i) ∧ Retry.WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (Winner.layer l) (gd.pos.leafAt l) active t
structure Done (p : Parts) (l : Fin 3) (gd : PairedVerify.Item) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Store.Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ charge l
  mem : MemEqOutside (frame l ++ Store.effects l cache) s t
  checkpoint : Resume.Saved p t sk msg top x fuel i j gd.pos
  digest : Mid.DigMem t gd
  slot : t.getMem (Carry.slot (parent l)) = s.getReg .x20
  out : result l gd j cache t y
  valid : ∀ win active c, y = some (win,active,c) → Range.Valid active
theorem finish {y : Store.Answer} (h : Store.result (entry l) l gd j cache s y) :
    result l gd j cache (s.setPC (endPC l y)) y := by
  match y with
  | none => exact ⟨rfl,h.2.prefixAt.keep (s := s) (fun _ _ => rfl),h.2.one,h.2.zero⟩
  | some (win,a,c) =>
    obtain ⟨_,ready,lower,⟨k,hk,ptr,winAt⟩,trace⟩ := h
    refine ⟨rfl,⟨ready.prefixAt.keep (s := s) (fun _ _ => rfl),ready.one,ready.zero⟩,lower,
      ⟨k,hk,ptr,winAt.bound,winAt.key,?_,winAt.size,winAt.digit⟩,?_⟩
    · exact Release.pair (a := Retry.heap l k) (b := Retry.heap l k) (s := s)
        (by omega) (fun _ _ => rfl) winAt.pair
    · exact FreshRows.recorded_keep (s := s) (fun _ _ _ => rfl) trace
theorem slot_keep (a : Store.Ready s j l cache) (cap : j ≤ REJ_CAP)
    (mem : MemEqOutside (Store.effects l cache) s t) :
    t.getMem (Carry.slot (parent l)) = s.getMem (Carry.slot (parent l)) := by
  have n := a.2 l le_rfl
  change j ≤ 25 at cap
  obtain ⟨lo,sep,_,_⟩ := Store.bounds l (show (Retry.wins l cache.wins).length < 26 by omega)
  have := FreshRows.slab_room l
  have ne : l.val ≠ 3 := by omega
  apply mem
  rw [show (Carry.slot (parent l)).toNat = 0x1a048+8*(l.val+1) by fin_cases l <;> rfl]
  simp [Store.effects,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame,Store.frame,Store.count]
  omega
open OracleComp OracleSpec StrideRun
abbrev Outcome := PrefixCache ⊕ Sig
def post (p : Parts) (gd : PairedVerify.Item) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j bill : Nat)
    (t : MachineState) (y : Outcome) (c : ExecCost) :=
  c.cycles ≤ bill ∧ match y with
    | .inr sig => Loop.Done p.image t (some sig)
    | .inl cache' =>
      ∃ l < 4, ∃ prev, cache' = prev.mark gd.pos l ∧ t.pc = Resume.exitPC 0x45cc l ∧
        Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Resume.Pending t j prev
def last (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : PairedVerify.Item) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active) :
    OracleComp HashSpec Outcome := do
  let some (f,d0) ← pairedOffer (againU fullUP) (skSeedOf sk) gd (sibling gd.pos 0 w0.pair)
    | return .inl (c.mark gd.pos 0)
  let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
  let os := [PairedVerify.NewRow.openLayer gd.pos 0 w0 a0 d0,PairedVerify.NewRow.openLayer gd.pos 1 w1 a1 w0.word,
    PairedVerify.NewRow.openLayer gd.pos 2 w2 a2 w1.word,o3]
  return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))
def left := SG_TRY - 730 - budget 2 - budget 1 - budget 0 - 28
def remaining := SG_TRY - 730 - charge 2 - charge 1 - charge 0 - 43
open Retry (WinAt heap recordAt wins)
structure Held (l : Fin 3) (gd : PairedVerify.Item) (win : Selected) (active : Active)
    (s : MachineState) (ptr : Word) : Prop where
  record : ∃ k < 26, ptr = w (recordAt l k) ∧ WinAt s l k (htTree l gd.pos.nat) win
  trace : Fold91.Trace.Recorded (Winner.layer l) (gd.pos.leafAt l) active s
  valid : Range.Valid active
variable {r : Fin 3} {win : Selected} {active : Active} {ptr : Word}
theorem Held.keep (h : Held r gd win active s ptr)
    (slab : ∀ a : Word, SFit.activeBase r ≤ a.toNat → a.toNat < SFit.activeBase (r.val+1) →
      t.getMem a = s.getMem a)
    (cells : ∀ k < 26, ∀ a : Word, (heap r k ≤ a.toNat ∧ a.toNat < heap r k+8*Release.words r) ∨
      (recordAt r k ≤ a.toNat ∧ a.toNat < recordAt r k+256) → t.getMem a = s.getMem a) :
    Held r gd win active t ptr := by
  obtain ⟨⟨k,hk,eq,h⟩,trace,valid⟩ := h
  obtain ⟨_,sep,up,_,_,len⟩ := Store.bounds r hk
  have key (d : Nat) (hd : d ≤ 22) :
      Retry.cell t (recordAt r k+8*d) = Retry.cell s (recordAt r k+8*d) := by
    apply cells k hk
    rw [bv_ofNat_toNat_of_lt (by omega)]
    right; omega
  refine ⟨⟨k,hk,eq,h.bound,(key 0 (by decide)).trans h.key,?_,h.size,
    fun j hj => ⟨(h.digit j hj).1,(key (1+j) (by omega)).trans (h.digit j hj).2⟩⟩,
    FreshRows.recorded_keep slab trace,valid⟩
  refine Release.pair (a := heap r k) (b := heap r k) (s := s) (by omega) ?_ h.pair
  intro d hd
  apply cells k hk
  rw [bv_ofNat_toNat_of_lt (by omega)]
  left; omega
theorem upper_frame (hr : l.val < r.val) (hk : n < 26) {m : Nat} (hm : m < 26)
    (a : Word) (ha : (heap r m ≤ a.toNat ∧ a.toNat < heap r m+8*Release.words r) ∨
      (recordAt r m ≤ a.toNat ∧ a.toNat < recordAt r m+256)) :
    ∀ x ∈ Store.frame l n, a.toNat < x.1 ∨ x.2 ≤ a.toNat := by
  have range (d : Fin 3) (k : Nat) :
      Retry.base k ≤ heap d k ∧ heap d k + 8*Release.words d ≤ Retry.base k + 0x20000 := by
    fin_cases d <;> simp [heap,Release.words,htHeight]
  have low := range r m
  have new := range l n
  have sep : heap l n + 8*Release.words l ≤ heap r m ∨
      heap r m + 8*Release.words r ≤ heap l n := by
    rcases lt_trichotomy m n with lt | eq | gt
    · have := Retry.separate lt
      unfold Retry.base SFit.retry at *
      omega
    · subst m
      fin_cases l <;> fin_cases r <;> first | contradiction | simp [heap,Release.words,htHeight]
    · have := Retry.separate gt
      unfold Retry.base SFit.retry at *
      omega
  simp [Store.frame,Store.count]
  unfold recordAt Retry.base SFit.retry at ha low new ⊢
  omega
variable {cost : ExecCost} {w' : Selected} {act : Active} {c : PrefixCache}
theorem Done.upper (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,c)) cost)
    (hr : l.val < r.val) (hn : (wins l cache.wins).length < 26)
    (old : Held r gd win active s ptr) : Held r gd win active t ptr := by
  have a := FreshRows.slab_room l
  have b := FreshRows.slab_room r
  have ne : l.val ≠ 3 := by omega
  apply old.keep
  · intro z lo hi
    have order : SFit.activeBase (l.val+1) ≤ SFit.activeBase r := by
      fin_cases l <;> fin_cases r <;> first | contradiction | decide
    obtain ⟨ll,lr,_,_⟩ := Store.bounds l hn
    apply h.mem
    simp [frame,Store.effects,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame,
      Store.frame,Store.count]
    omega
  · intro k hk z hz
    obtain ⟨ll,lr,lim,_⟩ := Store.bounds r hk
    have fr := upper_frame hr hn hk z hz
    apply h.mem
    simp only [Store.effects,List.forall_mem_append]
    refine ⟨?_,⟨?_,?_⟩,fr⟩ <;>
      simp [frame,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame] <;> omega
theorem Done.own (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,c)) cost) :
    Held l gd w' act t (t.getReg .x20) := ⟨h.out.2.2.2.1,h.out.2.2.2.2,h.valid _ _ _ rfl⟩
theorem Done.slot_keep (h : Done p 0 gd sk msg top x fuel i j cache s t (some (w',act,c)) cost)
    (hn : (wins 0 cache.wins).length < 26) :
    t.getMem (Carry.slot 2) = s.getMem (Carry.slot 2) := by
  obtain ⟨ll,lr,_,_⟩ := Store.bounds 0 hn
  apply h.mem
  simp [frame,Store.effects,FreshRows.workFrame,SFit.treeFrame,FreshRows.searchFrame,
    SFit.activeBase,Store.frame,Store.count,Carry.slot,w] at *
  omega
theorem Held.final (h : Held r gd win active s ptr)
    (mem : ∀ a, a ≠ 0x1a038 → a ≠ Carry.slot 0 → t.getMem a = s.getMem a) :
    Held r gd win active t ptr := by
  have := FreshRows.slab_room r
  apply h.keep
  · intro a lo hi
    apply mem <;> rintro rfl <;> fin_cases r <;> revert lo <;> decide
  · intro k hk a ha
    obtain ⟨ll,lr,_,_⟩ := Store.bounds r hk
    apply mem <;> rintro rfl <;> simp [Carry.slot,w] at ha <;> omega
structure Input (p : Parts) (gd : PairedVerify.Item) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
    (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : MachineState) : Prop where
  pc : t.pc = 0x54bc
  saved : Resume.Saved p t sk msg top x fuel i j gd.pos
  pending : Resume.Pending t j c
  digest : Mid.DigMem t gd
  two : Held 2 gd w2 a2 t (t.getMem (Carry.slot 2))
  one : Held 1 gd w1 a1 t (t.getMem (Carry.slot 1))
  zero : Held 0 gd w0 a0 t (t.getMem (Carry.slot 0))
  carry : t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2
def Suffix (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Input p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t →
    SimRun p.image t (last sk top x i gd c w2 w1 w0 a2 a1 a0) left
      (post p gd sk msg top x fuel i j remaining)
open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
def ZeroWord (ds : List Nat) : Prop :=
  ds.length = 21 ∧ S54F.Row.SelectorClip.r.Valid (fun i => ds.getD i 0) ∧ ds.sum = 448
theorem zero_ok {cr : Nat} {a : BitVec 256} (h : PairedVerify.choose0 cr a = true) :
    ZeroWord ((HT0.checked cr a).getD []) := by
  have ha := PairedVerify.check0 h
  rw [Bud.payload_checked] at ha
  have v := HT0.check_ok a _ cr ha.1
  exact ⟨v.1,v.2.1,v.2.2.1⟩
theorem map_word (ctx : Ctx) (cr : Nat) (tree : Tr) (k : Nat) (openPair : VT × VT → FtsOut) :
    PathInv (fun y => ∀ f ds, y = some (f,ds) → ZeroWord ds)
      (fullUP ctx (PairedVerify.choose0 cr) tree k >>= fun y =>
        pure (y.map fun v => (openPair v.1, (HT0.checked cr v.2).getD []))) :=
  (Store.full_acc _ _ _ _).bind fun y h => by
    rintro f ds e
    cases y with
    | none => cases e
    | some v =>
      cases e
      exact zero_ok (h v.1 v.2 rfl)
theorem fts_inv (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) :
    PathInv (fun y => ∀ f ds, y = some (f,ds) → ZeroWord ds)
      (pairedOffer fullUP seed gd sib) := by
  unfold pairedOffer
  refine (Out.all _).bind ?_
  rintro ⟨tops,g,eds⟩ _
  exact map_word _ _ _ _ (fun q => openFts (PairedVerify.old gd) q g eds)
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
