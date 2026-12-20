-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): attempt reserve 732.
-- Modified 2026-12-17 by ty-perbole. Relocate PR 1007’s scanRankCode into PR 1008’s signer padding.
-- Modified 2026-12-16. Share layer setup and embed the signer startup after the third layer.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Adjust address loads to the shared data layout. Relocate absolute addresses for shared width-43 tables. Reassemble both halves of the relocated address. Link the signer to its shorter NTT section. Use the shortened NTT section size. Adjust the address materialized with LUI and ADDI.
import ShrincsGolfCandidate.Match.Machine.SparsePad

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


def slot (l : Fin 4) := w (0x1a048+8*l.val)
def base (l : Fin 4) (i : Nat) := if l.val = 3 then 0x20000 else Retry.heap l i

variable {l : Fin 4} {im : Image} {pc : Word} {s t : MachineState} {gd : GoodDigest}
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
      t.getReg .x1 = s.getReg .x1 ∧
      ∀ a, a ≠ 0x1a038 → t.getMem a = s.getMem a := by
  exact ⟨_,symRun_reloc saveBlock rfl hc s hp (by simp only [Result.obligs,saveBlock.res,Oblig.all]),
    bv_reloc_pc0 pc 8,rfl,rfl,fun a h => by
      simp [SymState.toState_getMem,saveBlock.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a038#64 from h]⟩

def commonCode : List (BitVec 32) := [
  0x00369393#32, 0x0001a2b7#32, 0x007282b3#32, 0x0542b423#32, 0x000012b7#32, 0x007282b3#32,
  0x0e82b303#32, 0x00100293#32, 0x04568063#32, 0x00300293#32, 0x06568463#32, 0x00020537#32,
  0x00068663#32, 0x00008537#32, 0x20050513#32, 0x40aa0533#32, 0x20033393#32, 0x20000293#32,
  0x025383b3#32, 0x0000b6b7#32, 0x7e068693#32, 0x00005737#32, 0x94070713#32, 0x0580006f#32,
  0x00018537#32, 0x10050513#32, 0x40aa0533#32, 0x3c033393#32, 0x3e000293#32, 0x025383b3#32,
  0x02038393#32, 0x0000e6b7#32, 0xdb768693#32, 0x0000a737#32, 0x0fe70713#32, 0x0280006f#32,
  0x00020537#32, 0x13833393#32, 0x19c00293#32, 0x025383b3#32, 0x06438393#32, 0x0000d6b7#32,
  0x76368693#32, 0x0000a737#32, 0x30170713#32, 0x00730333#32, 0x00134313#32, 0x00531313#32,
  0x00650533#32, 0x00068313#32, 0x00070393#32, 0x00053683#32, 0x00853703#32, 0x0266f6b3#32,
  0x02677733#32, 0x02770733#32, 0x00d70733#32, 0x02677733#32, 0x0001a2b7#32, 0x02e2bc23#32,
  0x00008067#32
]

theorem commonCode_length : commonCode.length = 61 := rfl

shrincs_block ccHdrB := symRun {} (commonCode.take 9) 0x4dec#64 9
shrincs_block ccB1B := symRun {} ((commonCode.drop 9).take 2) 0x4e10#64 2
shrincs_block cc02aB := symRun {} ((commonCode.drop 11).take 2) 0x4e18#64 2
shrincs_block cc2B := symRun {} ((commonCode.drop 13).take 2) 0x4e20#64 2
shrincs_block cc02bB := symRun {} ((commonCode.drop 15).take 8) 0x4e28#64 8
shrincs_block cc1B := symRun {} ((commonCode.drop 24).take 11) 0x4e4c#64 11
shrincs_block cc3B := symRun {} ((commonCode.drop 36).take 9) 0x4e7c#64 9
shrincs_block ccTailB := symRun {} ((commonCode.drop 45).take 8) 0x4ea0#64 8

def stubPC (l : Fin 4) : Word := ![0x4170#64, 0x4de0#64, 0x4ab8#64, 0x4a68#64] l
def stub (l : Fin 4) : List (BitVec 32) :=
  ![[0x00000693#32, 0x479000ef#32],
    [0x00100693#32, 0x008000ef#32],
    [0x00200693#32, 0x330000ef#32],
    [0x00300693#32, 0x380000ef#32]] l
def goCarry1 : BitVec 32 := 0x0f80006f#32

theorem stub0_eq : stub 0 = Starts.carryStub0Words := rfl

private theorem step_addi {pc : Word} {op : BitVec 32} {rd rs : Reg} {imm : BitVec 12}
    (hc : CodeAt im pc [op]) (dec : decodeInstruction op = some (.base (.ADDI rd rs imm)))
    (hp : s.pc = pc) :
    Steps im s 1 1 ((s.setReg rd (s.getReg rs + signExtend12 imm)).setPC (pc + 4)) := by
  have f := (CodeAt.fetch_at hc 0 op rfl s (hp.trans (BitVec.add_zero _).symm)).trans dec
  refine Steps.step f ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp]

theorem common_run {retPC : Word} (hc : CodeAt im 0x4dec#64 commonCode)
    (hp : s.pc = 0x4dec#64) (hi : i < 26)
    (r13 : s.getReg .x13 = w l.val) (r1 : s.getReg .x1 = retPC) (al : retPC &&& ~~~1#64 = retPC)
    (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i))
    (pair : PairAt s (w (base l i)) (htShape l) q) (dg : DigMem s gd) :
    ∃ t k cyc, k ≤ 48 ∧ cyc ≤ 63 ∧ Steps im s k cyc t ∧ t.pc = retPC ∧
      t.getMem 0x1a038 = w (auth0Strip l (sibling gd.pos l q)).2 ∧
      t.getMem (slot l) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot l → t.getMem a = s.getMem a := by
  have cHdr : CodeAt im 0x4dec#64 (commonCode.take 9) := CodeAt.sub hc 0 9 (by decide)
  have cB1 : CodeAt im 0x4e10#64 ((commonCode.drop 9).take 2) := CodeAt.sub hc 9 2 (by decide)
  have c02a : CodeAt im 0x4e18#64 ((commonCode.drop 11).take 2) := CodeAt.sub hc 11 2 (by decide)
  have c2 : CodeAt im 0x4e20#64 ((commonCode.drop 13).take 2) := CodeAt.sub hc 13 2 (by decide)
  have c02b : CodeAt im 0x4e28#64 ((commonCode.drop 15).take 8) := CodeAt.sub hc 15 8 (by decide)
  have cJ02 : CodeAt im 0x4e48#64 [0x0580006f#32] := CodeAt.sub hc 23 1 (by decide)
  have c1 : CodeAt im 0x4e4c#64 ((commonCode.drop 24).take 11) := CodeAt.sub hc 24 11 (by decide)
  have cJ1 : CodeAt im 0x4e78#64 [0x0280006f#32] := CodeAt.sub hc 35 1 (by decide)
  have c3 : CodeAt im 0x4e7c#64 ((commonCode.drop 36).take 9) := CodeAt.sub hc 36 9 (by decide)
  have cTail : CodeAt im 0x4ea0#64 ((commonCode.drop 45).take 8) := CodeAt.sub hc 45 8 (by decide)
  have cRes : CodeAt im 0x4ec0#64 Sr.residueCode := CodeAt.sub hc 53 5 (by decide)
  have cSave : CodeAt im 0x4ed4#64 save := CodeAt.sub hc 58 2 (by decide)
  have cRet : CodeAt im 0x4edc#64 [0x00008067#32] := CodeAt.sub hc 60 1 (by decide)
  have lf := HtS.leaf_bound gd.pos l.isLt
  have slotBound : 0x1a048 ≤ (slot l).toNat ∧ (slot l).toNat ≤ 0x1a060 := by fin_cases l <;> decide
  have sH := symRun_sound ccHdrB cHdr s hp (by
    simp only [Result.obligs, ccHdrB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r13]
    fin_cases l <;> decide)
  let u := ccHdrB.res.toState s
  have slotEq : (BinOp.sll.eval (w l.val) 3#64 + 106568#64 : Word) = slot l := by
    unfold slot; fin_cases l <;> decide
  have leafEq : (BinOp.add.eval (BinOp.sll.eval (w l.val) 3#64) 4328#64 : Word) =
      S2795.Machine.Img.ADDR_POS + BitVec.ofNat 64 (8 + 8 * l.val) := by
    unfold S2795.Machine.Img.ADDR_POS; fin_cases l <;> decide
  have u_spill : u.getMem (slot l) = s.getReg .x20 := by
    simp only [u, Result.toState, SymState.toState_getMem, ccHdrB.res, memEval, Addr.eval, E.eval, r13, slotEq, if_true]
  have u_mem : ∀ a, a ≠ slot l → u.getMem a = s.getMem a := by
    intro a ha
    simp only [u, Result.toState, SymState.toState_getMem, ccHdrB.res, memEval, Addr.eval, E.eval, r13, slotEq, if_neg ha]
  have u_leaf : u.getReg .x6 = w (gd.pos.leafAt l) := by
    have ne : (S2795.Machine.Img.ADDR_POS + BitVec.ofNat 64 (8 + 8 * l.val) : Word) ≠ slot l := by
      unfold S2795.Machine.Img.ADDR_POS slot; fin_cases l <;> decide
    simp only [u, Result.toState, SymState.toState_getReg, ccHdrB.res, RegFile.get, E.eval, r13, leafEq, slotEq, if_neg ne]
    exact dg.leaf l l.isLt
  have u_13 : u.getReg .x13 = w l.val := r13
  have u_1 : u.getReg .x1 = retPC := r1
  have u_20 : u.getReg .x20 = s.getReg .x20 := rfl
  have mid : ∃ v km cm, km ≤ 15 ∧ cm ≤ 18 ∧ Steps im u km cm v ∧ v.pc = 0x4ea0#64 ∧
      v.getReg .x1 = retPC ∧ v.getReg .x10 = w (base l i) ∧ v.getReg .x6 = w (gd.pos.leafAt l) ∧
      v.getReg .x7 = w ((if (w (gd.pos.leafAt l)).ult (w (htDeep l)) then 1#64 else 0#64).toNat * htN l + (2^htHeight l - htN l)) ∧
      v.getReg .x5 = w (htN l) ∧
      (v.getReg .x13).toNat = htCarryT l ∧ (v.getReg .x14).toNat = 2^64 % htCarryT l ∧
      ∀ a, v.getMem a = u.getMem a := by
    have _ := u_20
    have sub (ne : l.val ≠ 3) (off : Nat) (hoff : off = Retry.recordAt l 0 - Retry.heap l 0) :
        s.getReg .x20 - w off = w (base l i) := by
      rw [key ne, base, if_neg ne, hoff, w, w, w]
      unfold Retry.recordAt Retry.heap Retry.base SFit.retry
      rw [bv_ofNat_sub (by split_ifs <;> omega) (by omega)]; congr 1; split_ifs <;> omega
    have idx_calc : ∃ y : Word, y = w (htN l) := ⟨_, rfl⟩
    fin_cases l
    · have pu : u.pc = 0x4e10#64 := by simp [u, Result.toState, ccHdrB.res, RegFile.get, E.eval, CmpOp.eval, r13]
      have s1 := symRun_sound ccB1B cB1 u pu (by simp [Result.obligs, ccB1B.res, Oblig.all])
      let u1 := ccB1B.res.toState u
      have pu1 : u1.pc = 0x4e18#64 := by simp [u1, Result.toState, ccB1B.res, RegFile.get, E.eval, CmpOp.eval, u_13]; decide
      have s2 := symRun_sound cc02aB c02a u1 pu1 (by simp [Result.obligs, cc02aB.res, Oblig.all])
      let u2 := cc02aB.res.toState u1
      have pu2 : u2.pc = 0x4e28#64 := by simp [u2, Result.toState, cc02aB.res, RegFile.get, E.eval, CmpOp.eval, show u1.getReg .x13 = w 0 from u_13]
      have s3 := symRun_sound cc02bB c02b u2 pu2 (by simp [Result.obligs, cc02bB.res, Oblig.all])
      have sJ := Sr.UO.Retry.jump cJ02 0x58 rfl (show (cc02bB.res.toState u2).pc = 0x4e48#64 from rfl)
      have h10 : ((cc02bB.res.toState u2).setPC (0x4e48#64 + signExtend21 0x58)).getReg .x10 = w (base 0 i) := by
        have hsub := sub (by decide) 0x20000 (by decide)
        simpa [Result.toState, SymState.toState_getReg, cc02bB.res, RegFile.get, E.eval, BinOp.eval,
          MachineState.getReg_setPC, BitVec.sub_eq_add_neg,
          show u2.getReg .x20 = s.getReg .x20 from rfl,
          show u2.getReg .x10 = w 0x20000 from rfl] using hsub
      refine ⟨_, 13, 16, by decide, by decide, Steps.of_eq (((s1.trans s2).trans s3).trans sJ) rfl (by decide), rfl, u_1, h10, u_leaf, ?_, rfl,
        by simp [Result.toState, SymState.toState_getReg, cc02bB.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC]; decide,
        by simp [Result.toState, SymState.toState_getReg, cc02bB.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC]; decide,
        fun _ => rfl⟩
      simp only [Result.toState, SymState.toState_getReg, cc02bB.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, show u2.getReg .x6 = w (gd.pos.leafAt 0) from u_leaf]
      rw [show w (htDeep 0) = 512#64 from rfl]
      cases (w (gd.pos.leafAt 0)).ult 512#64 <;> decide
    · have pu : u.pc = 0x4e4c#64 := by simp [u, Result.toState, ccHdrB.res, RegFile.get, E.eval, CmpOp.eval, r13]
      have s1 := symRun_sound cc1B c1 u pu (by simp [Result.obligs, cc1B.res, Oblig.all])
      have sJ := Sr.UO.Retry.jump cJ1 0x28 rfl (show (cc1B.res.toState u).pc = 0x4e78#64 from rfl)
      have h10 : ((cc1B.res.toState u).setPC (0x4e78#64 + signExtend21 0x28)).getReg .x10 = w (base 1 i) := by
        have hsub := sub (by decide) 0x18100 (by decide)
        simpa [Result.toState, SymState.toState_getReg, cc1B.res, RegFile.get, E.eval, BinOp.eval,
          MachineState.getReg_setPC, BitVec.sub_eq_add_neg,
          show u.getReg .x20 = s.getReg .x20 from rfl,
          show (18446744073709453056#64 : Word) = -w 0x18100 from rfl] using hsub
      refine ⟨_, 12, 15, by decide, by decide, Steps.of_eq (s1.trans sJ) rfl (by decide), rfl, u_1, h10, u_leaf, ?_, rfl,
        by simp [Result.toState, SymState.toState_getReg, cc1B.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC]; decide,
        by simp [Result.toState, SymState.toState_getReg, cc1B.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC]; decide,
        fun _ => rfl⟩
      simp only [Result.toState, SymState.toState_getReg, cc1B.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, u_leaf]
      rw [show w (htDeep 1) = 960#64 from rfl]
      cases (w (gd.pos.leafAt 1)).ult 960#64 <;> decide
    · have pu : u.pc = 0x4e10#64 := by simp [u, Result.toState, ccHdrB.res, RegFile.get, E.eval, CmpOp.eval, r13]; decide
      have s1 := symRun_sound ccB1B cB1 u pu (by simp [Result.obligs, ccB1B.res, Oblig.all])
      let u1 := ccB1B.res.toState u
      have pu1 : u1.pc = 0x4e18#64 := by simp [u1, Result.toState, ccB1B.res, RegFile.get, E.eval, CmpOp.eval, show u.getReg .x13 = w 2 from u_13]; decide
      have s2 := symRun_sound cc02aB c02a u1 pu1 (by simp [Result.obligs, cc02aB.res, Oblig.all])
      let u2 := cc02aB.res.toState u1
      have pu2 : u2.pc = 0x4e20#64 := by simp [u2, Result.toState, cc02aB.res, RegFile.get, E.eval, CmpOp.eval, show u1.getReg .x13 = w 2 from u_13]; decide
      have s2' := symRun_sound cc2B c2 u2 pu2 (by simp [Result.obligs, cc2B.res, Oblig.all])
      let u3 := cc2B.res.toState u2
      have s3 := symRun_sound cc02bB c02b u3 rfl (by simp [Result.obligs, cc02bB.res, Oblig.all])
      have sJ := Sr.UO.Retry.jump cJ02 0x58 rfl (show (cc02bB.res.toState u3).pc = 0x4e48#64 from rfl)
      have h10 : ((cc02bB.res.toState u3).setPC (0x4e48#64 + signExtend21 0x58)).getReg .x10 = w (base 2 i) := by
        have hsub := sub (by decide) 0x8200 (by decide)
        simpa [Result.toState, SymState.toState_getReg, cc02bB.res, cc2B.res, RegFile.get, E.eval, BinOp.eval,
          MachineState.getReg_setPC, BitVec.sub_eq_add_neg,
          show u3.getReg .x20 = s.getReg .x20 from rfl,
          show u3.getReg .x10 = w 0x8200 from (by simp [u3, Result.toState, SymState.toState_getReg, cc2B.res, RegFile.get, E.eval, BinOp.eval])] using hsub
      refine ⟨_, 15, 18, le_rfl, le_rfl, Steps.of_eq ((((s1.trans s2).trans s2').trans s3).trans sJ) rfl (by decide), rfl, u_1, h10, u_leaf, ?_, rfl,
        by simp [Result.toState, SymState.toState_getReg, cc02bB.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC]; decide,
        by simp [Result.toState, SymState.toState_getReg, cc02bB.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC]; decide,
        fun _ => rfl⟩
      simp only [Result.toState, SymState.toState_getReg, cc02bB.res, RegFile.get, E.eval, BinOp.eval, MachineState.getReg_setPC, show u3.getReg .x6 = w (gd.pos.leafAt 2) from u_leaf]
      rw [show w (htDeep 2) = 512#64 from rfl]
      cases (w (gd.pos.leafAt 2)).ult 512#64 <;> decide
    · have pu : u.pc = 0x4e10#64 := by simp [u, Result.toState, ccHdrB.res, RegFile.get, E.eval, CmpOp.eval, r13]; decide
      have s1 := symRun_sound ccB1B cB1 u pu (by simp [Result.obligs, ccB1B.res, Oblig.all])
      let u1 := ccB1B.res.toState u
      have pu1 : u1.pc = 0x4e7c#64 := by simp [u1, Result.toState, ccB1B.res, RegFile.get, E.eval, CmpOp.eval, show u.getReg .x13 = w 3 from u_13]
      have s2 := symRun_sound cc3B c3 u1 pu1 (by simp [Result.obligs, cc3B.res, Oblig.all])
      refine ⟨_, 11, 14, by decide, by decide, Steps.of_eq (s1.trans s2) rfl (by decide), rfl, u_1, rfl, u_leaf, ?_, rfl,
        by simp [Result.toState, SymState.toState_getReg, cc3B.res, RegFile.get, E.eval, BinOp.eval]; decide,
        by simp [Result.toState, SymState.toState_getReg, cc3B.res, RegFile.get, E.eval, BinOp.eval]; decide,
        fun _ => rfl⟩
      simp only [Result.toState, SymState.toState_getReg, cc3B.res, RegFile.get, E.eval, BinOp.eval, show u1.getReg .x6 = w (gd.pos.leafAt 3) from u_leaf]
      rw [show w (htDeep 3) = 312#64 from rfl]
      cases (w (gd.pos.leafAt 3)).ult 312#64 <;> decide
  obtain ⟨v, km, cm, hkm, hcm, sMid, pv, v_1, v_10, v_6, v_7, v_5, v_13, v_14, mv⟩ := mid
  obtain ⟨sib, hv⟩ := HtS.sibling_mem gd.pos l.isLt pair
  have sep := room l hi lf
  have away (off : Nat) (ho : off ≤ 8) : addr l i (gd.pos.leafAt l) + w off ≠ slot l := by
    unfold addr w Ne
    rw [bv_ofNat_add, bv_ofNat_add, ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at sep; omega)]
    omega
  have v_addr : v.getReg .x10 + (((v.getReg .x6 + v.getReg .x7) ^^^ 1#64) <<< 5) = addr l i (gd.pos.leafAt l) := by
    rw [v_10, v_6, v_7]
    have eq := address l (gd.pos.leafAt l) lf
    dsimp only at eq
    have h7 : w ((if (w (gd.pos.leafAt l)).ult (w (htDeep l)) then 1#64 else 0#64).toNat * htN l + (2^htHeight l - htN l)) =
        (if (w (gd.pos.leafAt l)).ult (w (htDeep l)) then 1#64 else 0#64) * w (htN l) + w (2^htHeight l - htN l) := by
      cases (w (gd.pos.leafAt l)).ult (w (htDeep l)) <;> simp [w, BitVec.ofNat_add]
    rw [h7, eq]; rfl
  have okM : accessValid (addr l i (gd.pos.leafAt l)) 8 = true ∧ accessValid (addr l i (gd.pos.leafAt l) + 8) 8 = true := by
    unfold addr w
    rw [bv_ofNat_add, show (8 : Word) = w 8 from rfl, w, bv_ofNat_add]
    constructor <;> apply accessValid_of_align8 <;> omega
  have sTail := symRun_sound ccTailB cTail v pv (by
    simp only [Result.obligs, ccTailB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    change accessValid (v.getReg .x10 + (((v.getReg .x6 + v.getReg .x7) ^^^ 1#64) <<< 5) + 8#64) 8 = true ∧
      accessValid (v.getReg .x10 + (((v.getReg .x6 + v.getReg .x7) ^^^ 1#64) <<< 5)) 8 = true
    rw [v_addr]; exact okM.symm)
  let z := ccTailB.res.toState v
  have z_lo : z.getReg .x13 = nodeLo0 (sibling gd.pos l q) := by
    have ha : z.getReg .x13 = v.getMem (addr l i (gd.pos.leafAt l)) := by
      simp only [z, Result.toState, SymState.toState_getReg, ccTailB.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
      exact congrArg v.getMem v_addr
    rw [ha, mv, u_mem _ (by simpa using away 0 (by decide))]; exact sib.1
  have z_hi : z.getReg .x14 = nodeLo1 (sibling gd.pos l q) := by
    have ha : z.getReg .x14 = v.getMem (addr l i (gd.pos.leafAt l) + 8) := by
      simp only [z, Result.toState, SymState.toState_getReg, ccTailB.res, RegFile.get, E.eval, BinOp.eval]
      exact congrArg (fun x => v.getMem (x + 8#64)) v_addr
    rw [ha, mv, u_mem _ (by simpa [w] using away 8 le_rfl)]; exact sib.2.1
  have cap : 0 < htCarryT l ∧ htCarryT l ≤ 2^20 := by fin_cases l <;> decide
  obtain ⟨d, cd, pd, val, rpres, md⟩ := Sr.residue_run cRes z rfl _ _ cap.1 cap.2 (.inl hv) z_lo z_hi v_13 v_14
  obtain ⟨e, de, pe, carry, r1e', me⟩ := save_run cSave pd
  have r1e : e.getReg .x1 = retPC := r1e'.trans ((rpres .x1 (by decide)).trans v_1)
  have fret := Steps.of_ret cRet 0 rfl e pe
  rw [show e.getReg .x1 &&& ~~~1#64 = retPC by rw [r1e]; exact al] at fret
  have tot := ((((sH.trans sMid).trans sTail).trans cd).trans de).trans fret
  have hHdrS : ccHdrB.res.steps = 9 := rfl
  have hHdrC : ccHdrB.res.cycles = 9 := rfl
  have hTailS : ccTailB.res.steps = 8 := rfl
  have hTailC : ccTailB.res.cycles = 8 := rfl
  refine ⟨_, 9 + km + 8 + 5 + 2 + 1, 9 + cm + 8 + 17 + 2 + 1, by omega, by omega,
    Steps.of_eq tot (by omega) (by omega), rfl, ?_, ?_, ?_⟩
  · simp only [MachineState.getMem_setPC]
    rw [carry, ← BitVec.toNat_inj, val, w]
    change (sibling gd.pos l q).toNat % htCarryT l = (BitVec.ofNat 64 ((sibling gd.pos l q).toNat % htCarryT l)).toNat
    exact (bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ cap.1) (by omega))).symm
  · simp only [MachineState.getMem_setPC]
    have hz : ∀ a, z.getMem a = v.getMem a := fun _ => rfl
    rw [me (slot l) (by unfold slot; fin_cases l <;> decide), md, hz, mv, u_spill]
  · intro a ha hb
    simp only [MachineState.getMem_setPC]
    have hz : ∀ a, z.getMem a = v.getMem a := fun _ => rfl
    rw [me a ha, md, hz, mv, u_mem a hb]

theorem stub_run {l : Fin 4} (hc : CodeAt im (stubPC l) (stub l))
    (cc : CodeAt im 0x4dec#64 commonCode) (hp : s.pc = stubPC l) (hi : i < 26)
    (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i))
    (pair : PairAt s (w (base l i)) (htShape l) q) (dg : DigMem s gd) :
    ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 65 ∧ Steps im s k cyc t ∧ t.pc = stubPC l + 8 ∧
      t.getMem 0x1a038 = w (auth0Strip l (sibling gd.pos l q)).2 ∧
      t.getMem (slot l) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot l → t.getMem a = s.getMem a := by
  fin_cases l
  · have c0 : CodeAt im 0x4170#64 [0x00000693#32] := CodeAt.sub hc 0 1 (by decide)
    have c1 : CodeAt im 0x4174#64 [0x479000ef#32] := CodeAt.sub hc 1 1 (by decide)
    have s0 := step_addi (rd := .x13) (rs := .x0) (imm := 0) c0 rfl hp
    let a := (s.setReg .x13 (s.getReg .x0 + signExtend12 0)).setPC (0x4170#64 + 4)
    have s1 := Steps.of_jal_ra (s := a) ((CodeAt.fetch_at c1 0 0x479000ef#32 rfl a rfl).trans rfl)
    let s2 := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0xc78#21)
    have hpb : PairAt s2 (w (base 0 i)) (htShape 0) q :=
      Release.pair (s := s) (t := s2) (l := 0) (a := base 0 i) (b := base 0 i) (by decide) (fun _ _ => rfl) pair
    have hdgb : DigMem s2 gd := Winner.digest_keep dg (fun _ _ _ => rfl)
    obtain ⟨t, k, cyc, hk, hcyc, st, pt, val, sp, mem⟩ := common_run (s := s2) (retPC := 0x4178#64) cc rfl hi rfl rfl (by decide) key hpb hdgb
    exact ⟨t, 1+1+k, 1+1+cyc, by omega, by omega, (s0.trans s1).trans st, pt, val, sp, mem⟩
  · have c0 : CodeAt im 0x4de0#64 [0x00100693#32] := CodeAt.sub hc 0 1 (by decide)
    have c1 : CodeAt im 0x4de4#64 [0x008000ef#32] := CodeAt.sub hc 1 1 (by decide)
    have s0 := step_addi (rd := .x13) (rs := .x0) (imm := 1) c0 rfl hp
    let a := (s.setReg .x13 (s.getReg .x0 + signExtend12 1)).setPC (0x4de0#64 + 4)
    have s1 := Steps.of_jal_ra (s := a) ((CodeAt.fetch_at c1 0 0x008000ef#32 rfl a rfl).trans rfl)
    let s2 := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x8#21)
    have hpb : PairAt s2 (w (base 1 i)) (htShape 1) q :=
      Release.pair (s := s) (t := s2) (l := 1) (a := base 1 i) (b := base 1 i) (by decide) (fun _ _ => rfl) pair
    have hdgb : DigMem s2 gd := Winner.digest_keep dg (fun _ _ _ => rfl)
    obtain ⟨t, k, cyc, hk, hcyc, st, pt, val, sp, mem⟩ := common_run (s := s2) (retPC := 0x4de8#64) cc rfl hi rfl rfl (by decide) key hpb hdgb
    exact ⟨t, 1+1+k, 1+1+cyc, by omega, by omega, (s0.trans s1).trans st, pt, val, sp, mem⟩
  · have c0 : CodeAt im 0x4ab8#64 [0x00200693#32] := CodeAt.sub hc 0 1 (by decide)
    have c1 : CodeAt im 0x4abc#64 [0x330000ef#32] := CodeAt.sub hc 1 1 (by decide)
    have s0 := step_addi (rd := .x13) (rs := .x0) (imm := 2) c0 rfl hp
    let a := (s.setReg .x13 (s.getReg .x0 + signExtend12 2)).setPC (0x4ab8#64 + 4)
    have s1 := Steps.of_jal_ra (s := a) ((CodeAt.fetch_at c1 0 0x330000ef#32 rfl a rfl).trans rfl)
    let s2 := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x330#21)
    have hpb : PairAt s2 (w (base 2 i)) (htShape 2) q :=
      Release.pair (s := s) (t := s2) (l := 2) (a := base 2 i) (b := base 2 i) (by decide) (fun _ _ => rfl) pair
    have hdgb : DigMem s2 gd := Winner.digest_keep dg (fun _ _ _ => rfl)
    obtain ⟨t, k, cyc, hk, hcyc, st, pt, val, sp, mem⟩ := common_run (s := s2) (retPC := 0x4ac0#64) cc rfl hi rfl rfl (by decide) key hpb hdgb
    exact ⟨t, 1+1+k, 1+1+cyc, by omega, by omega, (s0.trans s1).trans st, pt, val, sp, mem⟩
  · have c0 : CodeAt im 0x4a68#64 [0x00300693#32] := CodeAt.sub hc 0 1 (by decide)
    have c1 : CodeAt im 0x4a6c#64 [0x380000ef#32] := CodeAt.sub hc 1 1 (by decide)
    have s0 := step_addi (rd := .x13) (rs := .x0) (imm := 3) c0 rfl hp
    let a := (s.setReg .x13 (s.getReg .x0 + signExtend12 3)).setPC (0x4a68#64 + 4)
    have s1 := Steps.of_jal_ra (s := a) ((CodeAt.fetch_at c1 0 0x380000ef#32 rfl a rfl).trans rfl)
    let s2 := (a.setReg .x1 (a.pc + 4#64)).setPC (a.pc + signExtend21 0x380#21)
    have hpb : PairAt s2 (w (base 3 i)) (htShape 3) q :=
      Release.pair (s := s) (t := s2) (l := 3) (a := base 3 i) (b := base 3 i) (by decide) (fun _ _ => rfl) pair
    have hdgb : DigMem s2 gd := Winner.digest_keep dg (fun _ _ _ => rfl)
    obtain ⟨t, k, cyc, hk, hcyc, st, pt, val, sp, mem⟩ := common_run (s := s2) (retPC := 0x4a70#64) cc rfl hi rfl rfl (by decide) key hpb hdgb
    exact ⟨t, 1+1+k, 1+1+cyc, by omega, by omega, (s0.trans s1).trans st, pt, val, sp, mem⟩

theorem carry_to_setup (r : Fin 3) (hc : CodeAt im (stubPC ⟨r.val+1, by omega⟩) (stub ⟨r.val+1, by omega⟩))
    (cc : CodeAt im 0x4dec#64 commonCode) (go1 : CodeAt im 0x4de8#64 [goCarry1])
    (hp : s.pc = stubPC ⟨r.val+1, by omega⟩) (hi : i < 26)
    (key : r.val+1 ≠ 3 → s.getReg .x20 = w (Retry.recordAt (r.val+1) i))
    (pair : PairAt s (w (base ⟨r.val+1, by omega⟩ i)) (htShape (r.val+1)) q) (dg : DigMem s gd) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 66 ∧ Steps im s k cyc t ∧
      t.pc = ![0x4ee0#64, 0x4ac0#64, 0x4a70#64] r ∧
      t.getMem 0x1a038 = w (auth0Strip (r.val+1) (sibling gd.pos (r.val+1) q)).2 ∧
      t.getMem (slot ⟨r.val+1, by omega⟩) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot ⟨r.val+1, by omega⟩ → t.getMem a = s.getMem a := by
  obtain ⟨t, k, cyc, hk, hcyc, st, pt, val, sp, mem⟩ := stub_run hc cc hp hi key pair dg
  fin_cases r
  · have j := Sr.UO.Retry.jump go1 0xf8 rfl pt
    exact ⟨_, k+1, cyc+1, by omega, by omega, st.trans j, rfl, val, sp, mem⟩
  · exact ⟨t, k, cyc, by omega, by omega, st, pt, val, sp, mem⟩
  · exact ⟨t, k, cyc, by omega, by omega, st, pt, val, sp, mem⟩

theorem carry_to_fts (hc : CodeAt im 0x4170#64 (stub 0)) (cc : CodeAt im 0x4dec#64 commonCode)
    (toFts : CodeAt im 0x4178#64 [Starts.toFtsCtrlWord])
    (hp : s.pc = 0x4170#64) (hi : i < 26)
    (key : s.getReg .x20 = w (Retry.recordAt 0 i))
    (pair : PairAt s (w (base 0 i)) (htShape 0) q) (dg : DigMem s gd) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 66 ∧ Steps im s k cyc t ∧ t.pc = 0x2e68#64 ∧
      t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 q)).2 ∧
      t.getMem (slot 0) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot 0 → t.getMem a = s.getMem a := by
  obtain ⟨t, k, cyc, hk, hcyc, st, pt, val, sp, mem⟩ := stub_run (l := 0) hc cc hp hi (fun _ => key) pair dg
  have j := Sr.UO.Retry.jump toFts (0x1fecf0#21) rfl pt
  have hj : (0x4178#64 : Word) + signExtend21 (0x1fecf0#21) = 0x2e68#64 := by decide
  rw [hj] at j
  exact ⟨_, k+1, cyc+1, by omega, by omega, st.trans j, rfl, val, sp, mem⟩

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

def start (l : Fin 3) : Word := ![0x4de0#64, 0x4ab8#64, 0x4a68#64] l
def setupPC (l : Fin 3) : Word := ![0x4ee0#64, 0x4ac0#64, 0x4a70#64] l
def parent (l : Fin 3) : Fin 4 := ⟨l.val+1,by omega⟩
def exit (l : Fin 3) : BitVec 32 := ![0x7550006f#32, 0x3290006f#32, 0x2cd0006f#32] l
def go (l : Fin 3) : BitVec 32 := ![0x8a8ff06f#32, 0xcd4ff06f#32, 0xd30ff06f#32] l
def hit (l : Fin 3) : BitVec 32 := ![0xa50ff06f#32, 0x0080006f#32, 0x0080006f#32] l
def miss (l : Fin 3) : BitVec 32 := ![0xa49ff06f#32, 0xbadff06f#32, 0xeedff06f#32] l
def next (l : Fin 3) : Word := ![0x4170#64, 0x4de0#64, 0x4ab8#64] l

def setup (l : Fin 3) : List (BitVec 32) :=
  [0x0001a2b7#32, 0x00005337#32,
   ![0xf1430313#32, 0xaf430313#32, 0xaa430313#32] l,
   0x0462b023#32, 0x00fe01b7#32, 0x5f018193#32, 0x00fa0137#32,
   0x00001337#32, 0x0e033903#32,
   ![0x00995913#32, 0x01395913#32, 0x01c95913#32] l]

def row3b3c : List (BitVec 32) :=
  Carry.stub 3 ++ (setup 2 ++ ([go 2] ++ (Pre.preStub 2 ++ (Store.postStub 2 ++ ([Store.failHop 2] ++ ([hit 2] ++ ([miss 2] ++
  (Carry.stub 2 ++ (setup 1 ++ ([go 1] ++ (Pre.preStub 1 ++ (Store.postStub 1 ++ ([Store.failHop 1] ++
  (Pre.preCommon ++ (Store.postCommon ++ ([hit 1] ++ ([miss 1] ++ (Carry.stub 1 ++ ([Carry.goCarry1] ++
  (Carry.commonCode ++ (setup 0 ++ ([go 0] ++ (Pre.preStub 0 ++ (Store.postStub 0 ++ ([Store.failHop 0] ++ ([hit 0] ++ [miss 0]))))))))))))))))))))))))))

theorem row3b3c_length : row3b3c.length = 304 := by decide

def hlpHeader' : List (BitVec 32) := [
  0x0001a2b7#32, 0x0002b303#32, 0x0082b383#32, 0x000012b7#32, 0x0662b023#32, 0x0672b423#32,
  0x00003337#32, 0x52033383#32, 0x52833403#32, 0x0133d393#32, 0x02d41493#32, 0x009383b3#32,
  0x01345413#32, 0x000884b7#32, 0xc9948493#32, 0x02945533#32, 0x029475b3#32, 0x02059593#32,
  0x0203d613#32, 0x00c585b3#32, 0x0295d633#32, 0x0295f5b3#32, 0x02059593#32, 0x02039393#32,
  0x0203d393#32, 0x007585b3#32, 0x0295d5b3#32, 0x02061613#32, 0x00b605b3#32, 0x08b2b823#32,
  0x08a2bc23#32, 0x00001937#32, 0x50090913#32, 0x00fff637#32, 0xfb060613#32, 0x16000fef#32,
  0x0615b313#32, 0x00134313#32, 0x006585b3#32, 0x07e5b313#32, 0x00134313#32, 0x006585b3#32,
  0x00b93023#32, 0x00890913#32, 0x00ffe637#32, 0x7b060613#32, 0x13400fef#32, 0x00b93023#32,
  0x00890913#32, 0x06090993#32, 0x00ffd637#32, 0xf8060613#32, 0x11c00fef#32, 0x00b93023#32,
  0x00890913#32, 0xff3916e3#32, 0x00ffd637#32, 0x38060613#32, 0x10400fef#32, 0x06f5b313#32,
  0x00134313#32, 0x9c1fc06f#32
]

theorem hlpHeader'_length : hlpHeader'.length = 62 := rfl

def scanRankCode : List (BitVec 32) :=
  [0x00093503#32,0x00000593#32,0x00066303#32,0x02050063#32,0x00466383#32,0x00460613#32,
   0x00638463#32,0x00158593#32,0x00038313#32,0xfff50513#32,0xfe0514e3#32,0x000f8067#32]

theorem scanRankCode_length : scanRankCode.length = 12 := rfl

def body := row3b3c ++ (hlpHeader' ++ (Winner.helpers ++ (scanRankCode ++ DpBoot.embedded)))

theorem body_length : body.length = 612 := by
  simp only [body,List.length_append,row3b3c_length,hlpHeader'_length,Winner.helpers_length,
    scanRankCode_length,DpBoot.embedded_length]

shrincs_block setup0 := symRun {} (setup 0) 0x1000#64 10
shrincs_block setup1 := symRun {} (setup 1) 0x1000#64 10
shrincs_block setup2 := symRun {} (setup 2) 0x1000#64 10

variable {l : Fin 3} {p : Parts} {s t : MachineState} {gd : GoodDigest}
    {cache : PrefixCache} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel i j n : Nat} {q : VT × VT}

structure Layout (p : Parts) : Prop where
  extra : p.extra = []
  yes : p.win = 0x24d0106f#32
  no : p.fail = 0x62d0106f#32
  back : p.exit = exit

theorem data_addr (fit : p.Fits) (layout : Layout p) : dataBase p.runtime = 0xfe05f0 := by
  have eq := (Link.linked (Link.conversions p.body) _ (p.data_fit fit).1 (p.data_fit fit).2).2.2.2.1
  change dataBase p.runtime + 74624 + (p.extra ++ Sr.UO.Retry.Lower.books).length = 0xff35b0 at eq
  rw [List.length_append,layout.extra,List.length_nil,Sr.UO.Retry.Lower.books_length] at eq
  omega

structure At (p : Parts) (l : Fin 3) : Prop where
  carryStub : CodeAt p.image (Carry.stubPC (parent l)) (Carry.stub (parent l))
  carryCommon : CodeAt p.image 0x4dec#64 Carry.commonCode
  goCarry1 : CodeAt p.image 0x4de8#64 [Carry.goCarry1]
  args : CodeAt p.image (setupPC l) (setup l)
  launch : CodeAt p.image (setupPC l + 40) [go l]
  linked : Store.Linked p l
  yes : CodeAt p.image (Pre.hitExitPC l) [hit l]
  no : CodeAt p.image (Store.missExitPC l) [miss l]

theorem hlpHeader_at {im : Image} (hc : CodeAt im 0x4a68#64 body) :
    CodeAt im 0x4f28#64 hlpHeader' := by
  obtain ⟨_,r⟩ := split_code hc
  rw [Fold91.next,row3b3c_length] at r
  change CodeAt im 0x4f28#64 _ at r
  exact (split_code r).1

theorem scan_and_embedded_at {im : Image} (hc : CodeAt im 0x4a68#64 body) :
    CodeAt im 0x5114#64 scanRankCode ∧ CodeAt im 0x5144#64 DpBoot.embedded := by
  obtain ⟨_,r⟩ := split_code hc
  rw [Fold91.next,row3b3c_length] at r
  change CodeAt im 0x4f28#64 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,hlpHeader'_length] at r
  change CodeAt im 0x5020#64 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,Winner.helpers_length] at r
  change CodeAt im 0x5114#64 _ at r
  obtain ⟨scan,r⟩ := split_code r
  rw [Fold91.next,scanRankCode_length] at r
  change CodeAt im 0x5144#64 _ at r
  exact ⟨scan,r⟩

theorem linked (fit : p.Fits) (h : Layout p) (hc : CodeAt p.image 0x4a68#64 body) :
    (∀ k, At p k) ∧ CodeAt p.image 0x4170#64 (Carry.stub 0) ∧
      CodeAt p.image 0x4dec#64 Carry.commonCode ∧
      CodeAt p.image 0x4178#64 [Starts.toFtsCtrlWord] := by
  obtain ⟨rb,r⟩ := split_code hc
  rw [Fold91.next,row3b3c_length] at r
  change CodeAt p.image 0x4f28#64 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,hlpHeader'_length] at r
  change CodeAt p.image 0x5020#64 _ at r
  obtain ⟨helpers,_⟩ := split_code r
  have sh : CodeAt p.image 0x411c#64 Store.shared := p.storeShared_at fit
  have cs0 : CodeAt p.image 0x4170#64 (Carry.stub 0) := p.carryStub0_at fit
  have tf : CodeAt p.image 0x4178#64 [Starts.toFtsCtrlWord] := p.toFtsCtrl_at fit
  have cc : CodeAt p.image 0x4dec#64 Carry.commonCode := CodeAt.sub rb 225 61 (by decide)
  have gc1 : CodeAt p.image 0x4de8#64 [Carry.goCarry1] := CodeAt.sub rb 224 1 (by decide)
  have preC : CodeAt p.image 0x4b00#64 Pre.preCommon := CodeAt.sub rb 38 114 (by decide)
  have postC : CodeAt p.image 0x4cc8#64 Store.postCommon := CodeAt.sub rb 152 68 (by decide)
  have winJ : ∃ d, decodeInstruction p.win = some (.base (.JAL .x0 d)) ∧ 0x26d0 + signExtend21 d = 0x411c#64 := by
    rw [h.yes]; exact ⟨0x1a4c,rfl,rfl⟩
  have failJ : ∃ d, decodeInstruction p.fail = some (.base (.JAL .x0 d)) ∧ 0x2338 + signExtend21 d = 0x4164#64 := by
    rw [h.no]; exact ⟨0x1e2c,rfl,rfl⟩
  refine ⟨fun k => ?_, cs0, cc, tf⟩
  have startJ : ∃ d, decodeInstruction (p.exit k) = some (.base (.JAL .x0 d)) ∧
      Starts.pc (Winner.layer k) 8 + signExtend21 d = Pre.preStubPC k := by
    rw [h.back]; exact ⟨![0xf54#21,0xb28#21,0xacc#21] k, by fin_cases k <;> rfl, by fin_cases k <;> rfl⟩
  fin_cases k
  · exact ⟨CodeAt.sub rb 222 2 (by decide), cc, gc1, CodeAt.sub rb 286 10 (by decide), CodeAt.sub rb 296 1 (by decide),
      Store.linked helpers (CodeAt.sub rb 297 2 (by decide)) preC (CodeAt.sub rb 299 2 (by decide))
        (CodeAt.sub rb 301 1 (by decide)) postC sh winJ failJ startJ,
      CodeAt.sub rb 302 1 (by decide), CodeAt.sub rb 303 1 (by decide)⟩
  · exact ⟨CodeAt.sub rb 20 2 (by decide), cc, gc1, CodeAt.sub rb 22 10 (by decide), CodeAt.sub rb 32 1 (by decide),
      Store.linked helpers (CodeAt.sub rb 33 2 (by decide)) preC (CodeAt.sub rb 35 2 (by decide))
        (CodeAt.sub rb 37 1 (by decide)) postC sh winJ failJ startJ,
      CodeAt.sub rb 220 1 (by decide), CodeAt.sub rb 221 1 (by decide)⟩
  · exact ⟨CodeAt.sub rb 0 2 (by decide), cc, gc1, CodeAt.sub rb 2 10 (by decide), CodeAt.sub rb 12 1 (by decide),
      Store.linked helpers (CodeAt.sub rb 13 2 (by decide)) preC (CodeAt.sub rb 15 2 (by decide))
        (CodeAt.sub rb 17 1 (by decide)) postC sh winJ failJ startJ,
      CodeAt.sub rb 18 1 (by decide), CodeAt.sub rb 19 1 (by decide)⟩

theorem launch_run (fit : p.Fits) (layout : Layout p) (hc : At p l)
    (hp : s.pc = setupPC l) (pos : s.getMem 0x10e0 = w gd.pos.nat) :
    ∃ t, Steps p.image s 11 11 t ∧ t.pc = Starts.pc (Winner.layer l) ∧
      t.getReg .x3 = w (dataBase p.runtime) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = Store.postStubPC l ∧ ∀ a, a ≠ 0x1a040 → t.getMem a = s.getMem a := by
  have tr : s.getMem 0x10e0 >>> (htBitOffset l + htHeight l) = w (htTree l gd.pos.nat) := by
    rw [pos,w,bv_shr_ofNat_eq _ _ (Short.pos_lt gd.pos)]; rfl
  have pre : ∃ t, Steps p.image s 10 10 t ∧ t.pc = setupPC l + 40 ∧
      t.getReg .x3 = w 0xfe05f0 ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = Store.postStubPC l ∧ ∀ a, a ≠ 0x1a040 → t.getMem a = s.getMem a := by
    fin_cases l
    · exact ⟨_,symRun_reloc setup0 rfl hc.args s hp (by simp only [Result.obligs,setup0.res,Oblig.all]),
        rfl,rfl,tr,rfl,fun a h => by
          simp [SymState.toState_getMem,setup0.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a040#64 from h]⟩
    · exact ⟨_,symRun_reloc setup1 rfl hc.args s hp (by simp only [Result.obligs,setup1.res,Oblig.all]),
        rfl,rfl,tr,rfl,fun a h => by
          simp [SymState.toState_getMem,setup1.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a040#64 from h]⟩
    · exact ⟨_,symRun_reloc setup2 rfl hc.args s hp (by simp only [Result.obligs,setup2.res,Oblig.all]),
        rfl,rfl,tr,rfl,fun a h => by
          simp [SymState.toState_getMem,setup2.res,memEval,Addr.eval,E.eval,show a ≠ 0x1a040#64 from h]⟩
  obtain ⟨t,st,pt,gp,tree,tag,mem⟩ := pre
  rw [data_addr fit layout]
  exact ⟨_,st.trans (Sr.UO.Retry.jump hc.launch (![0x1ff0a8,0x1ff4d4,0x1ff530] l)
    (by fin_cases l <;> rfl) pt),by fin_cases l <;> rfl,gp,tree,tag,mem⟩

def frame (l : Fin 3) : List (Nat × Nat) :=
  [(0x1a038,0x1a048),(0x1a048+8*(l.val+1),0x1a050+8*(l.val+1))]

theorem prepare (fit : p.Fits) (layout : Layout p) (hc : At p l)
    (hp : s.pc = start l) (hn : n < 26)
    (key : (parent l).val ≠ 3 → s.getReg .x20 = w (Retry.recordAt (l.val+1) n))
    (pair : PairAt s (w (Carry.base (parent l) n)) (htShape (l.val+1)) q) (dg : DigMem s gd) :
    ∃ t k cyc, k ≤ 62 ∧ cyc ≤ 77 ∧ Steps p.image s k cyc t ∧ t.pc = Starts.pc (Winner.layer l) ∧
      t.getReg .x3 = w (dataBase p.runtime) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = Store.postStubPC l ∧
      t.getMem 0x1a038 = w (auth0Strip (l.val+1) (sibling gd.pos (l.val+1) q)).2 ∧
      t.getMem (Carry.slot (parent l)) = s.getReg .x20 ∧ MemEqOutside (frame l) s t := by
  obtain ⟨b,kb,cycb,hkb,hcycb,sb,pb,carry,slot,mb⟩ :=
    Carry.carry_to_setup l hc.carryStub hc.carryCommon hc.goCarry1 hp hn key pair dg
  obtain ⟨t,bt,pt,base,tr,tag,mt⟩ := launch_run (gd := gd) fit layout hc pb
    ((mb _ (by decide) (by fin_cases l <;> simp [Carry.slot, w])).trans dg.pos)
  refine ⟨t, kb+11, cycb+11, by omega, by omega, sb.trans bt, pt, base, tr, tag,
    (mt _ (by decide)).trans carry, (mt _ (by fin_cases l <;> simp [parent, Carry.slot, w])).trans slot, ?_⟩
  intro a ha
  simp [frame] at ha
  refine (mt a ?_).trans (mb a ?_ ?_)
  all_goals rintro rfl
  · change (106560 < _ ∨ _ ≤ 106560) ∧ _ at ha; omega
  · change (106552 < _ ∨ _ ≤ 106552) ∧ _ at ha; omega
  · have eq : (Carry.slot ⟨l.val+1, by omega⟩).toNat = 0x1a048+8*(l.val+1) := by fin_cases l <;> rfl
    rw [eq] at ha
    omega

def endPC (l : Fin 3) (y : Store.Answer) : Word :=
  if y.isSome then next l else Resume.exitPC 0x45cc (l.val+1)

theorem dispatch (hc : At p l) {y : Store.Answer} (out : Store.result l gd j cache s y) :
    Steps p.image s 1 1 (s.setPC (endPC l y)) := by
  cases y with
  | none =>
    have step := Sr.UO.Retry.jump hc.no (![0x1ffa48,0x1ffbac,0x1ffeec] l)
      (by fin_cases l <;> rfl) out.1
    have eq : Store.missExitPC l + signExtend21 (![0x1ffa48,0x1ffbac,0x1ffeec] l) = endPC l none :=
      by fin_cases l <;> rfl
    rwa [eq] at step
  | some z =>
    obtain ⟨win,a,c⟩ := z
    have step := Sr.UO.Retry.jump hc.yes (![0x1ff250,8,8] l) (by fin_cases l <;> rfl) out.1
    have eq : Pre.hitExitPC l + signExtend21 (![0x1ff250,8,8] l) = endPC l (some (win,a,c)) :=
      by fin_cases l <;> rfl
    rwa [eq] at step

def budget (l : Fin 3) := 62 + Store.budget l + 1
def charge (l : Fin 3) := Sr.UO.Retry.Lower.SFit2.fresh l + Sr.UO.Retry.Lower.price (Winner.layer l) + 78

def result (l : Fin 3) (gd : GoodDigest) (j : Nat) (cache : PrefixCache)
    (t : MachineState) : Store.Answer → Prop
  | none => t.pc = Resume.exitPC 0x45cc (l.val+1) ∧ Resume.Pending t j cache
  | some (win,active,c) =>
    t.pc = next l ∧ Resume.Pending t j c ∧ (∀ k < l.val, (Retry.wins k c.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (Retry.recordAt l i) ∧ Retry.WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (Winner.layer l) (gd.pos.leafAt l) active t

structure Done (p : Parts) (l : Fin 3) (gd : GoodDigest) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Store.Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ charge l
  mem : MemEqOutside (frame l ++ Store.effects l cache) s t
  checkpoint : Resume.Saved p t sk msg top x fuel i j gd.pos
  digest : DigMem t gd
  slot : t.getMem (Carry.slot (parent l)) = s.getReg .x20
  out : result l gd j cache t y
  valid : ∀ win active c, y = some (win,active,c) → Range.Valid active

theorem finish {y : Store.Answer} (h : Store.result l gd j cache s y) :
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

theorem run (fit : p.Fits) (layout : Layout p) (hc : At p l) (cap : j ≤ REJ_CAP)
    (hp : s.pc = start l) (hn : n < 26)
    (key : (parent l).val ≠ 3 → s.getReg .x20 = w (Retry.recordAt (l.val+1) n))
    (pair : PairAt s (w (Carry.base (parent l) n)) (htShape (l.val+1)) q)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : DigMem s gd)
    (a : Store.Ready s j l cache) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache) (budget l) (Done p l gd sk msg top x fuel i j cache s) := by
  obtain ⟨b,kb,cycb,hkb,hcycb,sb,pb,gp,tr,tag,carry,slot,mem⟩ := prepare fit layout hc hp hn key pair dg
  have checkpoint := sv.keep (t := b) fit (by
    intro z hz
    apply mem
    simp [frame]; omega)
  have dg' := Winner.digest_keep (t := b) dg (by
    intro z lo hi
    apply mem
    simp [frame]; omega)
  have live : Store.Ready b j l cache :=
    ⟨⟨a.1.prefixAt.keep (by
      intro z hz
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [frame]; omega),a.1.one,a.1.zero⟩,a.2⟩
  have call := Store.signTree_run fit hc.linked cap pb gp tr tag checkpoint dg' live _ carry
  have checked := call.inv (Range.selected _ _ _ _ _ _)
  refine (SimRun.then_steps_var (M := 1) (SimRun.steps_then sb checked) ?_).conseq
    (by unfold budget; omega) (fun _ _ _ a _ => a)
  rintro t y _ ⟨c,⟨h,valid⟩,_,rfl⟩ _
  refine ⟨1,1,_,le_rfl,dispatch hc h.out,?_,?_,h.checkpoint.keep fit (fun _ _ => rfl),
    Winner.digest_keep h.digest (fun _ _ _ => rfl),(slot_keep live cap h.frame).trans slot,finish h.out,valid⟩
  · have := h.cycles
    simp only [charge,ExecCost.add]; omega
  · intro z hz
    rw [List.forall_mem_append] at hz
    exact (h.frame z hz.2).trans (mem z hz.1)

open OracleComp OracleSpec StrideRun
abbrev Outcome := PrefixCache ⊕ Sig

def post (p : Parts) (gd : GoodDigest) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j bill : Nat)
    (t : MachineState) (y : Outcome) (c : ExecCost) :=
  c.cycles ≤ bill ∧ match y with
    | .inr sig => Loop.Done p.image t (some sig)
    | .inl cache' =>
      ∃ l < 4, ∃ prev, cache' = prev.mark gd.pos l ∧ t.pc = Resume.exitPC 0x45cc l ∧
        Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Resume.Pending t j prev

theorem row_then {steps bill : Nat} {f : Store.Answer → OracleComp HashSpec Outcome}
    (call : SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache) (budget l) (Done p l gd sk msg top x fuel i j cache s))
    (fail : f none = pure (.inl (cache.mark gd.pos (l.val+1))))
    (work : ∀ t win active c k, Done p l gd sk msg top x fuel i j cache s t
      (some (win,active,c)) k →
      SimRun p.image t (f (some (win,active,c))) steps (post p gd sk msg top x fuel i j bill)) :
    SimRun p.image s (signTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache >>= f) (budget l+steps)
      (post p gd sk msg top x fuel i j (charge l+bill)) := by
  refine SimRun.bind_flat call ?_
  intro t y k h _
  have bound := h.cycles
  match y with
  | none =>
    rw [fail]
    refine (SimRun.of_steps_val _ (Steps.refl _)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,l.val+1,by omega,cache,rfl,
      h.out.1,h.checkpoint,h.out.2⟩
  | some (win,active,c) =>
    refine (work t win active c k h).conseq le_rfl ?_
    rintro u z a ⟨bound',out⟩ _
    exact ⟨Nat.add_le_add bound bound',out⟩

theorem descend {r : Fin 3} (hr : l.val = r.val+1)
    {w' : Selected} {act : Active} {nextCache : PrefixCache} {cost : ExecCost}
    (fit : p.Fits) (layout : Layout p) (hc : At p r) (cap : j ≤ REJ_CAP)
    (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,nextCache)) cost) :
    SimRun p.image t (signTreeS (againU fullUP) (skSeedOf sk) gd.pos r
      (sibling gd.pos (r.val+1) w'.pair) nextCache) (budget r)
      (Done p r gd sk msg top x fuel i j nextCache t) := by
  obtain ⟨pos,ready,bounds,⟨idx,hi,ptr,win⟩,_⟩ := h.out
  have dst : next l = start r := by fin_cases l <;> fin_cases r <;> first | rfl | contradiction
  refine run fit layout hc cap (pos.trans dst) hi (fun _ => ?_) ?_ h.checkpoint h.digest
    ⟨ready,fun k hk => bounds k (by omega)⟩
  · rw [← hr]; exact ptr
  · have ne : (parent r).val ≠ 3 := by change r.val+1 ≠ 3; omega
    rw [Carry.base,if_neg ne,show (parent r).val = r.val+1 from rfl,← hr]
    exact win.pair

def last (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : GoodDigest) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active) :
    OracleComp HashSpec Outcome := do
  let some (f,d0) ← ftsOfferU (againU fullUP) (skSeedOf sk) gd (sibling gd.pos 0 w0.pair)
    | return .inl (c.mark gd.pos 0)
  let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
  let os := [openLayer gd.pos 0 w0 a0 d0,openLayer gd.pos 1 w1 a1 w0.word,
    openLayer gd.pos 2 w2 a2 w1.word,o3]
  return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))

def left := SG_TRY2 - 732 - budget 2 - budget 1 - budget 0 - 51
def remaining := SG_TRY2 - 732 - charge 2 - charge 1 - charge 0 - 66

theorem prices : budget 2+(budget 1+(budget 0+(51+left))) ≤ SG_TRY2-732 ∧
    charge 2+(charge 1+(charge 0+(66+remaining))) ≤ SG_TRY2-732 := by
  constructor <;> decide

def Finish (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
    {s u v b t : MachineState} {cache c2 c1 c0 : PrefixCache} {k2 k1 k0},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Done p 2 gd sk msg top x fuel i j cache s u (some (w2,a2,c2)) k2 →
    Done p 1 gd sk msg top x fuel i j c2 u v (some (w1,a1,c1)) k1 →
    Done p 0 gd sk msg top x fuel i j c1 v b (some (w0,a0,c0)) k0 →
    t.pc = 0x2e68#64 → t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2 →
    t.getMem (Carry.slot 0) = b.getReg .x20 →
    (∀ a, a ≠ 0x1a038 → a ≠ Carry.slot 0 → t.getMem a = b.getMem a) →
    SimRun p.image t (last sk top x i gd c0 w2 w1 w0 a2 a1 a0) left
      (post p gd sk msg top x fuel i j remaining)

theorem trees (fit : p.Fits) (layout : Layout p) (hc : ∀ k, At p k)
    (carry : CodeAt p.image 0x4170#64 (Carry.stub 0))
    (cc : CodeAt p.image 0x4dec#64 Carry.commonCode)
    (toFts : CodeAt p.image 0x4178#64 [Starts.toFtsCtrlWord]) (work : Finish p) :
    Resume.Trees p 0x45cc := by
  intro sk msg top x fuel i j cache s gd range total cap hp sv pref dig _ _ fail
  have ready : Store.Ready s j 2 cache :=
    ⟨Resume.Pending.start pref cap,fun k hk => (pref.win k (by omega)).1⟩
  have first := run (gd := gd) (q := top.pair) fit layout (hc 2) cap hp (by decide : 0 < 26)
    (fun h => False.elim (h rfl)) sv.heap sv dig ready
  unfold signAttemptS
  rw [if_neg (by simp [fail])]
  refine SimRun.conseq (P₁ := post p gd sk msg top x (fuel+1) i j
    (charge 2+(charge 1+(charge 0+(66+remaining))))) ?_ prices.1
    (fun _ _ _ h _ => ⟨h.1.trans prices.2,h.2⟩)
  refine row_then first rfl ?_
  intro u w2 a2 c2 k2 d2
  refine row_then (descend rfl fit layout (hc 1) cap d2) rfl ?_
  intro v w1 a1 c1 k1 d1
  refine row_then (descend rfl fit layout (hc 0) cap d1) rfl ?_
  intro b w0 a0 c0 k0 d0
  obtain ⟨pos,_,_,⟨idx,hi,key,win⟩,_⟩ := d0.out
  obtain ⟨t,kt,cyct,hkt,hcyct,st,pt,val,ptr,mem⟩ :=
    Carry.carry_to_fts (q := w0.pair) carry cc toFts pos hi key win.pair d0.digest
  have lastRun := work range total cap d2 d1 d0 pt val ptr mem
  refine (SimRun.steps_then st lastRun).conseq (by omega) ?_
  rintro _ _ _ ⟨z,⟨bound,out⟩,_,rfl⟩ _
  exact ⟨by simp only [ExecCost.add]; omega,out⟩

open Retry (WinAt heap recordAt wins)

structure Held (l : Fin 3) (gd : GoodDigest) (win : Selected) (active : Active)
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

structure Input (p : Parts) (gd : GoodDigest) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
    (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : MachineState) : Prop where
  pc : t.pc = 0x2e68#64
  saved : Resume.Saved p t sk msg top x fuel i j gd.pos
  pending : Resume.Pending t j c
  digest : DigMem t gd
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

theorem finish_of_suffix (fit : p.Fits) (work : Suffix p) : Finish p := by
  intro sk msg top x fuel i j gd w2 w1 w0 a2 a1 a0 s u v b t cache c2 c1 c0 k2 k1 k0
    range total cap d2 d1 d0 pt val ptr mem
  have cap' : j ≤ 25 := cap
  have n1 : (wins 1 c2.wins).length < 26 := lt_of_le_of_lt (d2.out.2.2.1 1 (by decide)) (by omega)
  have n0 : (wins 0 c1.wins).length < 26 := lt_of_le_of_lt (d1.out.2.2.1 0 (by decide)) (by omega)
  have old := d0.out.2.1
  have slot : (Carry.slot 0).toNat = 0x1a048 := rfl
  have low : (0x1a038 : Word).toNat = 0x1a038 := rfl
  refine work range total cap ⟨pt,d0.checkpoint.keep fit ?_,⟨old.prefixAt.keep ?_,old.one,old.zero⟩,
    Winner.digest_keep d0.digest ?_,?_,?_,?_,val⟩
  · intro a ha
    apply mem <;> rintro rfl <;> omega
  · intro a ha
    apply mem <;> intro e <;> apply congrArg BitVec.toNat at e <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at e <;> omega
  · intro a lo hi
    apply mem <;> rintro rfl <;> omega
  · rw [mem _ (by decide) (by decide),d0.slot_keep n0]
    change Held 2 gd w2 a2 t (v.getMem (Carry.slot (parent 1)))
    rw [d1.slot]
    exact (d0.upper (by decide) n0 (d1.upper (by decide) n1 d2.own)).final mem
  · rw [mem _ (by decide) (by decide)]
    change Held 1 gd w1 a1 t (b.getMem (Carry.slot (parent 0)))
    rw [d0.slot]
    exact (d0.upper (by decide) n0 d1.own).final mem
  · rw [ptr]
    exact d0.own.final mem

open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def askFts (gd : GoodDigest) (y : Option (FtsOut × List Nat)) :
    OracleComp HashSpec (Option (FtsOut × List Nat)) :=
  match y with
  | none => pure none
  | some (f,_) => do
    let _ ← hQuery (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 f.top.1 f.top.2)
    pure y

theorem fts_again (U : WordFn) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    ftsOfferU (againU U) seed gd sib = ftsOfferU U seed gd sib >>= askFts gd := by
  simp only [ftsOfferU,againU,bind_assoc]
  refine bind_congr fun ⟨tops,g,eds⟩ => bind_congr fun r => ?_
  rcases r with _ | ⟨q,a⟩
  · simp only [pure_bind]; rfl
  · simp only [pure_bind,bind_assoc,upCtx,if_true]; rfl

theorem map_word (ctx : Ctx) (cr : Nat) (tree : Tr) (k : Nat) (openPair : VT × VT → FtsOut) :
    PathInv (fun y => ∀ f ds, y = some (f,ds) → WotsOK 0 ds)
      (fullUP ctx (accU (skipOK 0) 0 cr) tree k >>= fun y =>
        pure (y.map fun v => (openPair v.1, (decodeHWotsTarget 0 cr v.2).getD []))) :=
  (Store.full_acc _ _ _ _).bind fun y h => by
    rintro f ds e
    cases y with
    | none => cases e
    | some v =>
      cases e
      exact Store.acc_word (by decide) (h v.1 v.2 rfl)

theorem fts_inv (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    PathInv (fun y => ∀ f ds, y = some (f,ds) → WotsOK 0 ds)
      (ftsOfferU fullUP seed gd sib) := by
  unfold ftsOfferU
  refine (Out.all _).bind ?_
  rintro ⟨tops,g,eds⟩ _
  exact map_word _ _ _ _ (fun q => openFts gd q g eds)

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
