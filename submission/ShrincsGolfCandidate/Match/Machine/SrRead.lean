-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): `publishCode7` (uses x7 instead of x29 in `tailPtr`), `indexSubCode`, `pubSubCode`, `read_publish_split`.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
set_option debug.skipKernelTC true

section E1SrLink


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

namespace Row

def fixBase (b : Word) : Word := if b = SG_PC_ms_search then SG_PC_ms_fix else KG_PC_ms_fix

def Hop (image : Image) (b : Word) (j p : Nat) : Prop :=
  ∀ s : MachineState, s.pc = ad b j → Steps image s 1 1 (s.setPC (ad (fixBase b) p))

theorem hopAt {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {d : BitVec 21}
    (hc : CodeAt image a code) (hw : code[j]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x0 d)))
    (s : MachineState) (hp : s.pc = ad a j) (hz : ad a j + signExtend21 d = z) :
    Steps image s 1 1 (s.setPC z) := by
  have st := ShrincsGolfCandidate.S2795.Machine.MemPreds.Steps.of_j ((CodeAt.fetch_at hc j w hw s hp).trans hd)
  rwa [hp, hz] at st

macro "hopProof" hc:ident j:num z:num : tactic => `(tactic| (
  intro s hp
  have h := ($hc).htip
  rw [← show 396 + $j = $z from rfl, ← adAdd] at hp
  rcases ($hc).site with hsite | hsite <;> rw [hsite] at h hp ⊢ <;>
    exact hopAt (j := $j) h rfl rfl s hp rfl))


theorem enter {a : Word} {code : List (BitVec 32)} {i j p : Nat} {w : BitVec 32}
    {d : BitVec 21} {r : Reg} (hc : CodeAt image a code) (hw : code[i]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL r d))) (hr : r = .x1 ∨ r = .x7)
    (jump : Hop image b j p) (e : ad a i + signExtend21 d = ad b j)
    (s : MachineState) (hp : s.pc = ad a i) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = ad (fixBase b) p ∧ t.getReg r = ad a (i + 1) ∧
      RegsPreserved [r] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have hf := (CodeAt.fetch_at hc i w hw s hp).trans hd
  have hs : ordinaryStep s (.base (.JAL r d)) =
      some ((s.setReg r (s.pc + 4#64)).setPC (s.pc + signExtend21 d)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  refine ⟨_, (Steps.step hf hs (Steps.refl _)).trans (jump _ ((congrArg (· + signExtend21 d) hp).trans e)), rfl, ?_, ?_, fun _ => by rcases hr with rfl | rfl <;> rfl⟩
  · rw [← adAdd a i 1, ← hp]; rcases hr with rfl | rfl <;> rfl
  · intro k hk
    simp only [List.mem_singleton] at hk
    rcases hr with rfl | rfl <;> cases k <;> first | rfl | exact absurd rfl hk

structure Path (image : Image) (b : Word) (n p : Nat) (cl : List Reg) (s t : MachineState) : Prop where
  run : Run image s t n
  pc : t.pc = ad b p
  regs : RegsPreserved cl s t


theorem seq {s t u : MachineState} {n m : Nat} (a : Run image s t n) (d : Run image t u m) :
    Run image s u (n + m) := by
  obtain ⟨i,j,h,k,x⟩ := a
  obtain ⟨l,o,f,g,y⟩ := d
  exact ⟨_,_,Nat.add_le_add h f, Nat.add_le_add k g, x.trans y⟩


theorem Path.trans {n m p q : Nat} {c₁ c₂ : List Reg} {s t u : MachineState}
    (h₁ : Path image b n p c₁ s t) (h₂ : Path image b m q c₂ t u) (c : List Reg)
    (k₁ : ∀ r ∈ c₁, r ∈ c := by decide) (k₂ : ∀ r ∈ c₂, r ∈ c := by decide) :
    Path image b (n + m) q c s u :=
  ⟨seq h₁.run h₂.run, h₂.pc, h₁.regs.trans h₂.regs k₁ k₂⟩




end Row



theorem or_fld {w : Word} {f v : Nat} (hf : f = 32 ∨ f = 48) (hv : v < 2 ^ 16) (h : w.toNat / 2 ^ f % 2 ^ 16 = 0) : (w ||| BitVec.ofNat 64 v <<< f).toNat = w.toNat + 2 ^ f * v := by
  have e : (BitVec.ofNat 64 v <<< f : Word).toNat = 2 ^ f * v := by
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt]
    rcases hf with rfl | rfl <;> omega
  have a0 : w &&& BitVec.ofNat 64 v <<< f = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (0#64 : Word).toNat = 0 from rfl, Nat.zero_testBit, Nat.testBit_two_pow_mul]
    by_cases c : f ≤ i
    · by_cases c' : i - f < 16
      · have := congrArg (fun n => n.testBit (i - f)) h
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit, c', decide_true, Bool.true_and] at this
        rw [show i = i - f + f by omega, this, Bool.false_and]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i - f))), Bool.and_false, Bool.and_false]
    · simp [c]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ a0, BitVec.toNat_add, e, Nat.mod_eq_of_lt]
  have := w.isLt
  rcases hf with rfl | rfl <;> omega

theorem hd1_lt {l : List Nat} {n : Nat} (h : ∀ k ∈ l, k < n) : hd1 l ≤ n := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons k l => exact h k List.mem_cons_self

theorem chain_snoc {f : Nat} {s t : MachineState} {eb j : Nat} : ∀ {l : List Nat}, l.Nodup → Chain f s eb l → fld f t eb j = 0 → (∀ k ∈ l, fld f t eb k = if l.getLast? = some k then j + 1 else fld f s eb k) →
    Chain f t eb (l ++ [j])
  | [], _, _, h0, _ => ⟨h0, trivial⟩
  | [k], _, _, h0, h => ⟨by rw [h k List.mem_cons_self]; simp [hd1], h0, trivial⟩
  | k :: k' :: l, hn, hc, h0, h => by
      have hn' := List.nodup_cons.mp hn
      have hl : (k :: k' :: l).getLast? = (k' :: l).getLast? := List.getLast?_cons_cons
      refine ⟨?_, chain_snoc hn'.2 hc.2 h0 fun z hz => by rw [h z (List.mem_cons_of_mem _ hz), hl]⟩
      rw [h k List.mem_cons_self, hl, if_neg (fun e => hn'.1 (List.mem_of_getLast? e))]
      exact hc.1


structure Lnk (f B eb bt n j x : Nat) (l : List Nat) (s t : MachineState) : Prop where
  bw : t.getMem (BitVec.ofNat 64 (B + 8 * x)) = BitVec.ofNat 64 (hd1 (l ++ [j]) + 2 ^ 32 * (j + 1))
  bo : ∀ y < 2 ^ bt, y ≠ x → t.getMem (BitVec.ofNat 64 (B + 8 * y)) = s.getMem (BitVec.ofNat 64 (B + 8 * y))
  v0 : ∀ k < n, t.getMem (BitVec.ofNat 64 (eb + 24 * k)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k))
  v1 : ∀ k < n, t.getMem (BitVec.ofNat 64 (eb + 24 * k + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k + 8))
  v2 : ∀ k < n, lw t eb k = lw s eb k + if l.getLast? = some k then 2 ^ f * (j + 1) else 0



shrincs_block lk0 := symRun {} (CODE_ms_link.take 7) 0x1000#64 7
shrincs_block lk1 := symRun {} ((CODE_ms_link.drop 8).take 7) 0x1000#64 7
shrincs_block lk2 := symRun {} ((CODE_ms_link.drop 15).take 2) 0x1000#64 2
shrincs_block lk3 := symRun { noAlias := true } ((CODE_ms_link.drop 18).take 14) 0x1000#64 14



theorem two_halves {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : BitVec.ofNat 64 x ||| BitVec.ofNat 64 y <<< 32 = BitVec.ofNat 64 (x + 2 ^ 32 * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]; omega






end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLink

section E1SrRead


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

shrincs_block rd1 := symRun { noAlias := true } (CODE_ms_read.take 2) 0x1000#64 2
shrincs_block rd2 := symRun {} ((CODE_ms_read.drop 3).take 2) 0x1000#64 2
shrincs_block rd4 := symRun {} ((CODE_ms_read.drop 6).take 1) 0x1000#64 1
shrincs_block rdX := symRun {} ((CODE_ms_read.drop 9).take 1) 0x1000#64 1
shrincs_block rd5 := symRun { noAlias := true } ((CODE_ms_read.drop 11).take 18) 0x1000#64 18









open ShrincsGolfCandidate.S2769.Scheme


theorem pairsP_cons_mod (m : Nat) (l r : PSt) (x : Nat) (L R : List Nat) :
    pairsP m l r (x :: L) R =
      (inResidue m r.es R ((l.at' x).toNat % m)).map (fun y => (x,y)) ++ pairsP m l r L R := by
  rw [pairsP_cons]
  congr 2
  exact List.filter_congr fun _ _ => Bool.beq_comm


end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrRead

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000
variable {im : Image} {pc : Word}

def clearCode : List (BitVec 32) := [0x00033023#32, 0x00830313#32, 0xfe731ce3#32]
shrincs_block clearBlock := symRun {} clearCode 0x1000#64 3

theorem clear_turn (hc : CodeAt im pc clearCode) (s : MachineState) (hp : s.pc = pc)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (hl : a+8 ≤ z)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if a+8 = z then pc + 12 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (a+8) ∧ RegsPreserved [.x6] s t ∧
      t.getMem (BitVec.ofNat 64 a) = 0 ∧
      ∀ p, p ≠ BitVec.ofNat 64 a → t.getMem p = s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hv : accessValid (s.getReg .x6) 8 = true := by
    rw [start]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have e : s.getReg .x6 + 8#64 = BitVec.ofNat 64 (a+8) := by rw [start]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_reloc clearBlock (by decide) hc s hp ?_,?_,e,SymState.regsPreserved rfl s _,?_,?_⟩
  · simpa only [Result.obligs, clearBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero] using hv
  · simp only [SymState.toState_pc, clearBlock.res, E.eval, BinOp.eval, CmpOp.eval, e, stop]
    have iff : BitVec.ofNat 64 (a+8) = BitVec.ofNat 64 z ↔ a+8 = z := by
      rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    simp only [bne_iff_ne, ne_eq, iff]
    by_cases h : a+8 = z
    · rw [if_neg (by simp [h]), if_pos h]; exact bv_reloc_pc0 pc 12
    · rw [if_pos h, if_neg h]; simp
  · simp [SymState.toState_getMem,clearBlock.res,memEval,Addr.eval,E.eval,start]
  · intro p h
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv he
    simp only [clearBlock.res, List.mem_singleton] at he
    subst kv
    simpa only [Addr.eval, E.eval, start, BitVec.add_zero] using h

def indexCode : List (BitVec 32) := [
  0x0044e303#32, 0x0304b383#32, 0x0266f6b3#32, 0x02677733#32, 0x02770733#32,
  0x00d70733#32, 0x02677733#32, 0x00c4e303#32, 0x00371713#32, 0x00e30333#32,
  0x00289393#32, 0x00730e33#32, 0x004e4313#32]
shrincs_block indexBlock := symRun {} indexCode 0x1000#64 13

theorem clear_run (hc : CodeAt im pc clearCode) (n : Nat) (hn : 0 < n)
    (a z : Nat) (ha : a % 8 = 0) (hz : z ≤ MEMORY_BYTES) (len : a+8*n = z)
    (s : MachineState) (hp : s.pc = pc)
    (start : s.getReg .x6 = BitVec.ofNat 64 a) (stop : s.getReg .x7 = BitVec.ofNat 64 z) :
    ∃ t, Steps im s (3*n) (3*n) t ∧ t.pc = pc + 12 ∧
      t.getReg .x6 = BitVec.ofNat 64 z ∧ RegsPreserved [.x6] s t ∧
      (∀ i < n, t.getMem (BitVec.ofNat 64 (a+8*i)) = 0) ∧
      MemEqOutside [(a,z)] s t := by
  induction n generalizing a s with
  | zero => omega
  | succ n ih =>
    have hm : MEMORY_BYTES = 2^24 := rfl
    obtain ⟨u,run,pu,ru,gu,zero,mem⟩ := clear_turn hc s hp a z ha hz (by omega) start stop
    have away : ∀ p : Word, p.toNat < a ∨ z ≤ p.toNat → u.getMem p = s.getMem p := by
      intro p h
      apply mem
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at h
      omega
    by_cases h : n = 0
    · subst n
      have e : a+8 = z := by omega
      rw [if_pos e] at pu
      refine ⟨u, run, pu, by rw [ru,e], gu, ?_, fun p h => away p (h _ (List.mem_cons_self ..))⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact zero
    rw [if_neg (by omega)] at pu
    obtain ⟨v,r,p,g,keep,cl,out⟩ := ih (by omega) (a+8) (by omega) (by omega) u pu ru
      ((gu _ (by decide)).trans stop)
    rw [show 3*(n+1) = 3+3*n by omega]
    refine ⟨v,run.trans r,p,g,gu.trans keep (by decide) (by decide),?_,?_⟩
    · rintro (_|i) hi
      · rw [out]
        · exact zero
        simp only [List.mem_singleton, forall_eq, Nat.mul_zero, Nat.add_zero]
        rw [bv_ofNat_toNat_of_lt (by omega)]
        omega
      · rw [show a+8*(i+1) = a+8+8*i by omega]
        exact cl i (by omega)
    · intro p h
      have he : p.toNat < a ∨ z ≤ p.toNat := h _ (List.mem_cons_self ..)
      rw [out, away _ he]
      simp only [List.mem_singleton, forall_eq]
      omega

structure RowAt (s : MachineState) (a m b : Nat) : Prop where
  align : a % 8 = 0
  bound : a + 64 ≤ 0x60000
  modulus : (extractWord32 (s.getMem (BitVec.ofNat 64 a)) 1).toNat = m
  buckets : (extractWord32 (s.getMem (BitVec.ofNat 64 (a+8))) 1).toNat = b
  radix : (s.getMem (BitVec.ofNat 64 (a+48))).toNat = 2^64 % m

def slot (b x side : Nat) := b + 8*x + 4*side

/-- Yukon XO: flipping bit 2 of an 8-aligned base plus `c < 8` is adding `c ^^^ 4`. -/
theorem xor4_split (k c : Nat) (hc : c < 2^3) : (2^3*k + c) ^^^ 4 = 2^3*k + (c ^^^ 4) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h4 : c ^^^ 4 < 2^3 := Nat.xor_lt_two_pow hc (by decide)
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add k hc, Nat.testBit_two_pow_mul_add k h4, Nat.testBit_xor]
  split
  · rfl
  · have : Nat.testBit 4 j = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (by decide : 4 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this]

/-- Yukon XO: the other side's slot is this side's slot with bit 2 flipped (`xori x6,x28,4`). -/
theorem slot_xor4 {b x side : Nat} (ba : b % 8 = 0) (hb : b < 2^32) (hx : x < 2^20) (hs : side < 2) :
    BitVec.ofNat 64 (slot b x side) ^^^ 4#64 = BitVec.ofNat 64 (slot b x (1-side)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : slot b x side < 2^64 := by unfold slot; omega
  have h2 : slot b x (1-side) < 2^64 := by unfold slot; omega
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt h1, bv_ofNat_toNat_of_lt h2]
  show slot b x side ^^^ 4 = slot b x (1-side)
  unfold slot
  obtain ⟨q, hq⟩ : ∃ q, b + 8*x = 2^3*q := ⟨(b+8*x)/8, by omega⟩
  rw [hq, show 2^3*q + 4*(1-side) = 2^3*q + (4*side ^^^ 4) by interval_cases side <;> rfl]
  exact xor4_split q (4*side) (by omega)

theorem index_run (hc : CodeAt im pc indexCode) (s : MachineState) (hp : s.pc = pc)
    (a m b side : Nat) (hm : 0 < m) (hu : m ≤ 2^20) (hs : side < 2) (ba : b % 8 = 0)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (par : s.getReg .x17 = BitVec.ofNat 64 side)
    (v : Node) (hv : InMerkle v ∨ m = 1)
    (lo : s.getReg .x13 = nodeLo0 v) (hi : s.getReg .x14 = nodeLo1 v) :
    ∃ t, Steps im s 13 25 t ∧ t.pc = pc + 52 ∧
      t.getReg .x6 = BitVec.ofNat 64 (slot b (v.toNat % m) (1-side)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (slot b (v.toNat % m) side) ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x28] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have ha := row.align
  have hb := row.bound
  have hm' : MEMORY_BYTES = 2^24 := rfl
  let d := (extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64
  let k := s.getMem (s.getReg .x9 + 48#64)
  have hd : d.toNat = m := by
    simp [d,base,row.modulus]; omega
  have hk : k.toNat = 2^64 % m := by
    unfold k
    rw [base, bv_ofNat_add a 48, row.radix]
  have bb : (extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 1).zeroExtend 64 =
      BitVec.ofNat 64 b := by
    rw [base, bv_ofNat_add a 8, ← row.buckets]
    apply BitVec.eq_of_toNat_eq
    simp
  have red : rv64_remu (rv64_remu (s.getReg .x14) d * k + rv64_remu (s.getReg .x13) d) d =
      BitVec.ofNat 64 (v.toNat % m) := by
    rw [lo, hi]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by have := Nat.mod_lt v.toNat hm; omega)]
    exact (residue_eq v d k (by omega) (by omega) (by rw [hd]; exact hk) (by rw [hd]; exact hv)).trans (by rw [hd])
  have offset : BitVec.ofNat 64 b + (BitVec.ofNat 64 (v.toNat % m) <<< 3) =
      BitVec.ofNat 64 (b + 8*(v.toNat % m)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have h28 : (extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 1).zeroExtend 64 +
      (rv64_remu (rv64_remu (s.getReg .x14) d * k + rv64_remu (s.getReg .x13) d) d <<< 3) +
      (s.getReg .x17 <<< 2) = BitVec.ofNat 64 (slot b (v.toNat % m) side) := by
    rw [bb, red, offset, par]
    interval_cases side <;> exact bv_ofNat_add _ _
  have hb32 : b < 2^32 := by
    rw [← row.buckets]
    exact BitVec.isLt _
  refine ⟨_,symRun_reloc indexBlock (by decide) hc s hp ?_,bv_reloc_pc0 pc 52,?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,indexBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  · change ((extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 1).zeroExtend 64 +
      (rv64_remu (rv64_remu (s.getReg .x14) d * k + rv64_remu (s.getReg .x13) d) d <<< 3) +
      (s.getReg .x17 <<< 2)) ^^^ 4#64 = _
    rw [h28]
    exact slot_xor4 ba hb32 (by have := Nat.mod_lt v.toNat hm; omega) hs
  · change (extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 1).zeroExtend 64 +
      (rv64_remu (rv64_remu (s.getReg .x14) d * k + rv64_remu (s.getReg .x13) d) d <<< 3) +
      (s.getReg .x17 <<< 2) = _
    exact h28


def Queue (s : MachineState) (p eb : Nat) (xs : List Nat) : Prop :=
  (s.getHalfword (BitVec.ofNat 64 p)).toNat = hd1 xs ∧
  (s.getHalfword (BitVec.ofNat 64 (p+2))).toNat = hd1 xs.reverse ∧
  Chain 32 s eb xs

def Queues (s : MachineState) (b m side eb : Nat) (es : List PEnt) (n : Nat) : Prop :=
  ∀ x < m, Queue s (slot b x side) eb (inResidue m es (List.range n) x)

theorem clear_queues {s : MachineState} {a n b m : Nat} (lo : a ≤ b) (hi : b+8*m ≤ a+8*n)
    (ha : a % 8 = 0) (hb : b % 8 = 0) (hz : a+8*n ≤ MEMORY_BYTES)
    (cl : ∀ i < n, s.getMem (BitVec.ofNat 64 (a+8*i)) = 0)
    (side eb : Nat) (hs : side < 2) (es : List PEnt) :
    Queues s b m side eb es 0 := by
  intro x hx
  have hm : MEMORY_BYTES = 2^24 := rfl
  have h : ∀ off < 4, s.getHalfword (BitVec.ofNat 64 (slot b x side + off)) = 0 := by
    intro off hf
    have e : alignToDword (BitVec.ofNat 64 (slot b x side + off)) =
        BitVec.ofNat 64 (a+8*((b-a)/8+x)) := by
      apply BitVec.eq_of_toNat_eq
      unfold slot
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [MachineState.getHalfword,e,cl _ (by omega)]
    simp [extractHalfword]
  refine ⟨?_,?_,trivial⟩
  · exact congrArg BitVec.toNat (h 0 (by decide))
  · rw [h 2 (by decide)]; rfl

def headCode : List (BitVec 32) := [0x00035383#32]

theorem head_run (hc : CodeAt im pc headCode) (s : MachineState) (hp : s.pc = pc)
    (p : Nat) (reg : s.getReg .x6 = BitVec.ofNat 64 p) (ha : p % 2 = 0)
    (hz : p+2 ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+4 ∧
      (t.getReg .x7).toNat = (s.getHalfword (BitVec.ofNat 64 p)).toNat ∧
      RegsPreserved [.x7] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hf : fetch im s = some (.base (.LHU .x7 .x6 0)) :=
    (CodeAt.fetch_at hc 0 0x00035383#32 rfl s (by simpa using hp)).trans rfl
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (s.getReg .x6) 2 = true := by
    rw [reg]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LHU .x7 .x6 0)) =
      some ((s.setReg .x7 ((s.getHalfword (s.getReg .x6)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, show signExtend12 0#12 = 0#64 from rfl, acc]
  refine ⟨_,Steps.step hf step (Steps.refl _),congrArg (· + 4) hp,?_,?_,fun _ => rfl⟩
  · change ((s.getHalfword (s.getReg .x6)).zeroExtend 64).toNat = _
    rw [reg]
    simp; omega
  · intro r hr
    exact MachineState.getReg_setReg_ne s .x7 r _ (fun h => hr (by simp [h]))


def stateCode : List (BitVec 32) := [0x0274a023#32, 0x0018c893#32, 0x0114ae23#32]
shrincs_block stateBlock := symRun { noAlias := true } stateCode 0x1000#64 3

private theorem halves (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 0 = v ∧
    extractWord32 (replaceWord32 w 1 v) 1 = v ∧
    extractWord32 (replaceWord32 w 1 v) 0 = extractWord32 w 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp [extractWord32, replaceWord32, hi,
      show 32+i < 64 by omega, show i < 64 by omega]
  · rw [show 4294967295#64 = (BitVec.allOnes 32).zeroExtend 64 by rfl]
    rw [BitVec.zeroExtend, BitVec.getElem_setWidth]
    simp
  · rw [show 4294967295#32 = BitVec.allOnes 32 by rfl]
    simp only [BitVec.getElem_allOnes, implies_true]

theorem state_run (hc : CodeAt im pc stateCode) (s : MachineState) (hp : s.pc = pc)
    (a side : Nat) (ha : a % 8 = 0) (hb : a + 64 ≤ 0x60000) (hs : side < 2)
    (base : s.getReg .x9 = BitVec.ofNat 64 a) (par : s.getReg .x17 = BitVec.ofNat 64 side)
    (small : (s.getReg .x7).toNat < 2^16) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a+32))) 0).toNat = (s.getReg .x7).toNat ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a+24))) 1).toNat = 1-side ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (a+24))) 0 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (a+24))) 0 ∧
      RegsPreserved [.x17] s t ∧ MemEqOutside [(a+24,a+40)] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have step := symRun_reloc stateBlock (by decide) hc s hp (by
    simp only [Result.obligs,stateBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := stateBlock.res.st.toState s (stateBlock.res.pc.eval s + (pc - 4096#64))
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (a+24) then
        replaceWord32 (s.getMem (BitVec.ofNat 64 (a+24))) 1 (BitVec.ofNat 32 (1-side))
      else if q = BitVec.ofNat 64 (a+32) then
        replaceWord32 (s.getMem (BitVec.ofNat 64 (a+32))) 0 ((s.getReg .x7).truncate 32)
      else s.getMem q := by
    simp only [t,SymState.toState_getMem,stateBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      StoreKind.merge,base,par,bv_ofNat_add a 24,bv_ofNat_add a 32]
    interval_cases side <;> rfl
  refine ⟨t,step,bv_reloc_pc0 pc 12,?_,?_,?_,SymState.regsPreserved rfl s _,?_⟩
  · have ne : BitVec.ofNat 64 (a+32) ≠ BitVec.ofNat 64 (a+24) := by
      rw [ne_eq,← BitVec.toNat_inj, bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [mem,if_neg ne,if_pos rfl,(halves _ _).1]
    simp; omega
  · rw [mem,if_pos rfl,(halves _ _).2.1,BitVec.toNat_ofNat]; omega
  · rw [mem,if_pos rfl,(halves _ _).2.2]
  · intro p h
    have hh : p.toNat < a+24 ∨ a+40 ≤ p.toNat := h _ (List.mem_cons_self ..)
    rw [mem,if_neg,if_neg] <;> rintro rfl <;> rw [bv_ofNat_toNat_of_lt (by omega)] at hh <;> omega


def readCode := indexCode ++ headCode ++ stateCode

theorem read_prefix (hc : CodeAt im pc readCode) (s : MachineState) (hp : s.pc = pc)
    (a m b eb : Nat) (hm : 0 < m) (hu : m ≤ 2^20)
    (ba : b % 8 = 0) (hiB : b + 8*m ≤ MEMORY_BYTES)
    (loE : 0x700000 ≤ eb) (bound : eb + 24 * 65536 ≤ 2^64)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (X Y : List PEnt) (st nl nr : Nat)
    (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (he : st / 2 < if st % 2 = 0 then nl else nr)
    (par : s.getReg .x17 = BitVec.ofNat 64 (st%2))
    (small : st / 2 < 65535)
    (queues : Queues s b m (1-st%2) eb (if st % 2 = 0 then Y else X)
      (if st % 2 = 0 then min (st/2) nr else min (st/2+1) nl)) :
    let v := ((if st % 2 = 0 then X else Y).getD (st / 2) default).v
    InMerkle v ∨ m = 1 → s.getReg .x13 = nodeLo0 v → s.getReg .x14 = nodeLo1 v →
    ∃ t, Steps im s 17 29 t ∧ t.pc = pc + 68 ∧
      t.getReg .x28 = BitVec.ofNat 64 (slot b (v.toNat % m) (st%2)) ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a+24))) 1).toNat = (st+1)%2 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (a+24))) 0 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (a+24))) 0 ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x17,.x28] s t ∧ MemEqOutside [(a+24,a+40)] s t ∧
      ∃ xs, (extractWord32 (t.getMem (BitVec.ofNat 64 (a+32))) 0).toNat = hd1 xs ∧
        Chain 32 t eb xs ∧ newP m (X.take nl) (Y.take nr) st = xs.map
          (fun k => if st%2 = 0 then (st/2,k) else (k,st/2)) := by
  intro v hv lo hi
  have ci : CodeAt im pc indexCode := by
    have h := CodeAt.sub hc 0 13 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have ch : CodeAt im (pc+52) headCode := CodeAt.sub hc 13 1 (by decide)
  have cs : CodeAt im (pc+56) stateCode := CodeAt.sub hc 14 3 (by decide)
  obtain ⟨u,ru,pu,opp,own,gu,mu⟩ := index_run ci s hp a m b (st%2) hm hu
    (by omega) ba row base par v hv lo hi
  have lt := Nat.mod_lt v.toNat hm
  obtain ⟨w,rw',pw,head,gw,mw⟩ := head_run ch u pu _ opp (by unfold slot; omega)
    (by unfold slot; omega)
  have eq : ∀ p, w.getMem p = s.getMem p := fun p => (mw p).trans (mu p)
  have h16 : (w.getReg .x7).toNat < 2^16 := by rw [head]; exact BitVec.isLt _
  rw [MachineState.getHalfword,mu] at head
  have hg := gu.trans gw (fun _ h => h) (by decide)
  rw [BitVec.add_assoc] at pw
  obtain ⟨t,rt,pt,first,next,cnt,gt,mt⟩ := state_run cs w pw a (st%2) row.align row.bound
    (by omega) ((hg _ (by decide)).trans base) ((hg _ (by decide)).trans par) h16
  refine ⟨t,(ru.trans rw').trans rt,by rw [pt,BitVec.add_assoc]; rfl,
    (gt _ (by decide)).trans ((gw _ (by decide)).trans own),by omega,
    by rw [cnt,eq],hg.trans gt (by decide) (by decide),fun p h => (mt p h).trans (eq p),?_⟩
  have hq := queues _ lt
  refine ⟨_,first.trans (head.trans hq.1),Chain.congr ?_ hq.2.2,newP_read_mod hl hr he⟩
  intro i hi
  have il := List.mem_range.mp (List.mem_filter.mp hi).1
  split at il <;> have : i < 65536 := by omega
  all_goals
    unfold fld lw
    rw [mt,eq]
    simp only [List.mem_singleton, forall_eq]
    have := row.bound
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega


structure Publish (s t : MachineState) (p eb j : Nat) : Prop where
  head : (t.getHalfword (BitVec.ofNat 64 p)).toNat =
    let h := (s.getHalfword (BitVec.ofNat 64 p)).toNat
    if h = 0 then j+1 else h
  tail : (t.getHalfword (BitVec.ofNat 64 (p+2))).toNat = j+1
  other : ∀ a, a % 2 = 0 → a < MEMORY_BYTES → eb + 24*(j+1) ≤ a → a+2 ≤ p ∨ p+4 ≤ a →
    t.getHalfword (BitVec.ofNat 64 a) = s.getHalfword (BitVec.ofNat 64 a)
  link : ∀ k ≤ j, fld 32 t eb k =
    if (s.getHalfword (BitVec.ofNat 64 (p+2))).toNat = k+1 then j+1 else fld 32 s eb k

private theorem tail_eq (xs : List Nat) (k : Nat) :
    hd1 xs.reverse = k + 1 ↔ xs.getLast? = some k := by
  rw [← List.head?_reverse]
  cases xs.reverse <;> simp [hd1]

theorem publish_queues {s t : MachineState} {b m side eb j : Nat} {es : List PEnt}
    (ba : b % 8 = 0) (bs : side < 2) (be : eb+24*(j+1) ≤ b) (bz : b+8*m ≤ MEMORY_BYTES)
    (hm : 0 < m) (q : Queues s b m side eb es j)
    (fresh : fld 32 s eb j = 0)
    (write : Publish s t (slot b ((es.getD j default).v.toNat % m) side) eb j) :
    Queues t b m side eb es (j+1) := by
  generalize hx : (es.getD j default).v.toNat % m = x at write
  have lt : x < m := hx ▸ Nat.mod_lt _ hm
  let xs := inResidue m es (List.range j) x
  have link (k : Nat) (hk : k ≤ j) :
      fld 32 t eb k = if xs.getLast? = some k then j+1 else fld 32 s eb k := by
    simp only [write.link k hk, (q x lt).2.1, tail_eq, xs]
  intro y hy
  rw [List.range_succ, inResidue, List.filter_append, List.filter_cons, List.filter_nil, hx]
  by_cases eq : x = y
  · subst y
    rw [if_pos (by simp)]
    have end0 : fld 32 t eb j = 0 := by
      rw [link j le_rfl, if_neg, fresh]
      intro h
      exact Nat.lt_irrefl j (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? h)).1)
    refine ⟨?_,?_,chain_snoc (List.nodup_range.filter _) (q x lt).2.2 end0
      (fun k hk => link k (List.mem_range.mp (List.mem_filter.mp hk).1).le)⟩
    · change _ = hd1 (xs ++ [j])
      rw [write.head]
      have h : (s.getHalfword (BitVec.ofNat 64 (slot b x side))).toNat = hd1 xs := (q x lt).1
      simp only [h]
      cases xs <;> simp [hd1]
    · rw [List.reverse_append]
      exact write.tail
  · rw [if_neg (by simpa using eq), List.append_nil]
    have h := q y hy
    refine ⟨?_, ?_, Chain.congr ?_ h.2.2⟩
    · rw [write.other _ (by unfold slot; omega) (by unfold slot; omega) (by unfold slot; omega) (by unfold slot; omega)]
      exact h.1
    · rw [write.other _ (by unfold slot; omega) (by unfold slot; omega) (by unfold slot; omega) (by unfold slot; omega)]
      exact h.2.1
    · intro k hk
      rw [link k (List.mem_range.mp (List.mem_filter.mp hk).1).le, if_neg]
      intro e
      exact eq ((beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_getLast? e)).2).symm.trans
        (beq_iff_eq.mp (List.mem_filter.mp hk).2))


private theorem keepHigh (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 1 = extractWord32 w 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractWord32, replaceWord32, hi, show 32+i < 64 by omega, show i < 64 by omega,
    BitVec.zeroExtend, BitVec.getElem_setWidth]
  rw [show 18446744069414584320#64 = ~~~((BitVec.allOnes 32).zeroExtend 64) from rfl]
  rw [BitVec.getElem_not, BitVec.zeroExtend, BitVec.getElem_setWidth]
  simp

private theorem half32 (w : Word) (d : Nat) (hd : d < 8) :
    (extractHalfword w (d/2)).toNat =
    (extractWord32 w (d/4)).toNat / 2^(16*(d%4/2)) % 65536 := by
  interval_cases d <;>
    simp [extractHalfword, extractWord32, BitVec.toNat_ushiftRight] <;> omega

def Store (s t : MachineState) (p v : Nat) : Prop :=
  (∀ a, a % 2 = 0 → a < MEMORY_BYTES →
    (t.getHalfword (BitVec.ofNat 64 a)).toNat =
      if a = p then v % 65536 else if a = p+2 then v / 65536 % 65536
      else (s.getHalfword (BitVec.ofNat 64 a)).toNat) ∧
  ∀ q : Word, q.toNat < p - p%8 ∨ p - p%8 + 8 ≤ q.toNat → t.getMem q = s.getMem q

private theorem store_effect (s : MachineState) (p v : Nat)
    (ha : p % 4 = 0) (hz : p+4 ≤ MEMORY_BYTES) :
    Store s (s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)) p v := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have pt := bv_ofNat_toNat_of_lt (show p < 2^64 by omega)
  constructor
  · intro a ae az
    have at' := bv_ofNat_toNat_of_lt (show a < 2^64 by omega)
    simp only [MachineState.getHalfword, MachineState.setWord32, byteOffset_eq, pt, at']
    by_cases h : alignToDword (BitVec.ofNat 64 a) = alignToDword (BitVec.ofNat 64 p)
    · have e := congrArg BitVec.toNat h
      rw [alignToDword_toNat,alignToDword_toNat,pt,at'] at e
      rw [h, MachineState.getMem_setMem_eq, half32 _ _ (by omega), half32 _ _ (by omega)]
      generalize s.getMem _ = w
      have hh : (p%8/4 = 0 ∨ p%8/4 = 1) := by omega
      have ha' : a%8/4 = 0 ∨ a%8/4 = 1 := by omega
      rcases hh with h0 | h0 <;> rcases ha' with h1 | h1 <;> rw [h0,h1]
      · rw [(halves _ _).1, BitVec.toNat_ofNat]
        have : a%8%4/2 = 0 ∨ a%8%4/2 = 1 := by omega
        rcases this with h2 | h2 <;> rw [h2] <;> split_ifs <;> omega
      · rw [keepHigh,if_neg (by omega),if_neg (by omega)]
      · rw [(halves _ _).2.2,if_neg (by omega),if_neg (by omega)]
      · rw [(halves _ _).2.1, BitVec.toNat_ofNat]
        have : a%8%4/2 = 0 ∨ a%8%4/2 = 1 := by omega
        rcases this with h2 | h2 <;> rw [h2] <;> split_ifs <;> omega
    · rw [MachineState.getMem_setMem_ne h]
      rw [← BitVec.toNat_inj,alignToDword_toNat,alignToDword_toNat,pt,at'] at h
      rw [if_neg (by omega),if_neg (by omega)]
  · intro q h
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,← BitVec.toNat_inj,alignToDword_toNat,pt]
    omega

def publishCode : List (BitVec 32) := [
  0x002e5303#32, 0x02030063#32, 0x00131e93#32, 0x006e8eb3#32, 0x003e9e93#32,
  0x01d803b3#32, 0xfe838393#32, 0x00f3aa23#32, 0x000e5303#32,
  0x01079393#32, 0x0063e3b3#32, 0x00031463#32, 0x00f3e3b3#32, 0x007e2023#32]

shrincs_block tailPtr := symRun {} ((publishCode.drop 2).take 5) 0x1000#64 5
shrincs_block packSlot := symRun {} ((publishCode.drop 9).take 3) 0x1000#64 3
shrincs_block setHead := symRun {} ((publishCode.drop 12).take 1) 0x1000#64 1

theorem loadHalf {off : BitVec 12} (s : MachineState)
    (hf : fetch im s = some (.base (.LHU .x6 .x28 off)))
    {a : Nat} (addr : s.getReg .x28 + signExtend12 off = BitVec.ofNat 64 a)
    (ha : a%2 = 0) (hz : a+2 ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = s.pc+4 ∧
      t.getReg .x6 = BitVec.ofNat 64 (s.getHalfword (BitVec.ofNat 64 a)).toNat ∧
      RegsPreserved [.x6] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LHU .x6 .x28 off)) =
      some ((s.setReg .x6 ((s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc]
  refine ⟨_,Steps.step hf step (Steps.refl _),rfl,?_,?_,fun _ => rfl⟩
  · change (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64 = _
    apply BitVec.eq_of_toNat_eq
    simp
  · intro r hr
    exact MachineState.getReg_setReg_ne s .x6 r _ (fun h => hr (by simp [h]))

private theorem storeWord {off : BitVec 12} {r d : Reg} (s : MachineState)
    (hf : fetch im s = some (.base (.SW r d off)))
    {p v : Nat} (addr : s.getReg r + signExtend12 off = BitVec.ofNat 64 p)
    (val : s.getReg d = BitVec.ofNat 64 v) (ha : p%4 = 0) (hz : p+4 ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = s.pc+4 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ Store s t p v := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (BitVec.ofNat 64 p) 4 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.SW r d off)) =
      some ((s.setWord32 (BitVec.ofNat 64 p) (BitVec.ofNat 32 v)).setPC (s.pc + 4)) := by
    have e : (BitVec.ofNat 64 v).truncate 32 = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toNat_eq
      simp
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, addr, acc, val, e]
  exact ⟨_,Steps.step hf step (Steps.refl _),rfl,fun _ => rfl,store_effect s p v ha hz⟩

private theorem tail_ptr (hc : CodeAt im pc publishCode) (s : MachineState)
    (hp : s.pc = pc+8) (eb k : Nat) (base : s.getReg .x16 = BitVec.ofNat 64 eb)
    (tail : s.getReg .x6 = BitVec.ofNat 64 (k+1)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ t.getReg .x7 = BitVec.ofNat 64 (eb+24*k) ∧
      RegsPreserved [.x7,.x29] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  refine ⟨_,symRun_reloc tailPtr rfl (CodeAt.sub hc 2 5 (by decide)) s hp trivial,
    (bv_reloc_pc0 _ 20).trans (BitVec.add_assoc ..),?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change s.getReg .x16 + (((s.getReg .x6 <<< 1) + s.getReg .x6) <<< 3) + 18446744073709551592#64 = _
  rw [tail,base,t24,bv_ofNat_add]
  rw [show eb + 24*(k+1) = eb+24*k+24 by omega, ← bv_ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem combine (j h : Nat) (hj : j < 65536) (hh : h < 65536) :
    (BitVec.ofNat 64 j <<< 16 ||| BitVec.ofNat 64 h) = BitVec.ofNat 64 (65536*j+h) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt (by omega : h < 2^16)]

private theorem slot_pack (hc : CodeAt im pc publishCode) (s : MachineState)
    (hp : s.pc = pc+36) (j h : Nat) (hj : j < 65536) (hh : h < 65536)
    (idx : s.getReg .x15 = BitVec.ofNat 64 j) (head : s.getReg .x6 = BitVec.ofNat 64 h) :
    ∃ t, Steps im s (if h = 0 then 4 else 3) (if h = 0 then 4 else 3) t ∧
      t.pc = pc+52 ∧ t.getReg .x7 = BitVec.ofNat 64 (65536*j + if h = 0 then j else h) ∧
      RegsPreserved [.x7] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc packSlot rfl (CodeAt.sub hc 9 3 (by decide)) s hp trivial
  let u := packSlot.res.st.toState s (packSlot.res.pc.eval s + (pc+36-4096#64))
  have g : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
  have mem : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have x7 : u.getReg .x7 = BitVec.ofNat 64 (65536*j+h) := by
    change (s.getReg .x15 <<< 16 ||| s.getReg .x6) = _
    rw [idx,head,combine j h hj hh]
  have next : u.pc = if h = 0 then pc+48 else pc+52 := by
    simp only [u,SymState.toState_pc,packSlot.res,E.eval,CmpOp.eval,head,bne_iff_ne,ne_eq]
    have eq : BitVec.ofNat 64 h = 0#64 ↔ h = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    by_cases h0 : h = 0
    · rw [if_neg (by simp [h0]),if_pos h0]
      exact (bv_reloc_pc0 _ 12).trans (BitVec.add_assoc ..)
    · rw [if_pos (mt eq.mp h0),if_neg h0]
      exact (bv_reloc_pc0 _ 16).trans (BitVec.add_assoc ..)
  by_cases h0 : h = 0
  · subst h
    rw [if_pos rfl] at next
    have st := symRun_reloc setHead rfl (CodeAt.sub hc 12 1 (by decide)) u next trivial
    refine ⟨_,step.trans st,(bv_reloc_pc0 _ 4).trans (BitVec.add_assoc ..),?_,
      g.trans (SymState.regsPreserved (clob := [.x7]) rfl u _) (by decide) (by decide),mem⟩
    change (u.getReg .x7 ||| u.getReg .x15) = BitVec.ofNat 64 (65536*j+j)
    rw [x7,g _ (by decide),idx,← combine j 0 hj (by decide)]
    simpa using combine j j hj hj
  · simp only [if_neg h0] at next ⊢
    exact ⟨u,step,next,x7,g,mem⟩

private theorem Store.frame {s t u w : MachineState} {p v : Nat}
    (st : Store u w p v) (mu : ∀ q, u.getMem q = s.getMem q)
    (mw : ∀ q, t.getMem q = w.getMem q) : Store s t p v := by
  constructor
  · intro a ha hz
    have e := st.1 a ha hz
    simp only [MachineState.getHalfword,mu,mw] at e ⊢
    exact e
  · intro q h
    rw [mw, st.2 q h,mu]

private def linkAddr (eb k : Nat) := eb+24*(k-1)+20

private theorem link_run (hc : CodeAt im pc publishCode) (s : MachineState)
    (hp : s.pc = pc) (p eb j h k : Nat)
    (pa : p % 4 = 0) (ea : eb % 8 = 0) (sep : eb+24*(j+1) ≤ p) (hz : p+4 ≤ MEMORY_BYTES)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 p) (base : s.getReg .x16 = BitVec.ofNat 64 eb)
    (idx : s.getReg .x15 = BitVec.ofNat 64 (j+1))
    (head : (s.getHalfword (BitVec.ofNat 64 p)).toNat = h)
    (tail : (s.getHalfword (BitVec.ofNat 64 (p+2))).toNat = k)
    (hk : k ≤ j) (empty : k = 0 ↔ h = 0) :
    ∃ t, Steps im s (if k = 0 then 2 else 9) (if k = 0 then 2 else 9) t ∧
      t.pc = pc+36 ∧ t.getReg .x6 = BitVec.ofNat 64 h ∧ RegsPreserved [.x6,.x7,.x29] s t ∧
      (if k = 0 then ∀ q, t.getMem q = s.getMem q else Store s t (linkAddr eb k) (j+1)) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hf : fetch im s = some (.base (.LHU .x6 .x28 2)) :=
    (CodeAt.fetch_at hc 0 0x002e5303#32 rfl s (by simpa using hp)).trans rfl
  obtain ⟨u,run,pu,ru,gu,mu⟩ := loadHalf s hf (a := p+2)
    (by rw [ptr]; exact bv_ofNat_add _ 2) (by omega) (by omega)
  rw [tail] at ru
  rw [hp] at pu
  have hf' : fetch im u = some (.base (.BEQ .x6 .x0 32)) :=
    (CodeAt.fetch_at hc 1 0x02030063#32 rfl u pu).trans rfl
  let w := u.setPC (if k = 0 then pc+36 else pc+8)
  have br : Steps im u 1 1 w := by
    have eq : BitVec.ofNat 64 k = 0#64 ↔ k = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    refine Steps.step hf' ?_ (Steps.refl _)
    change some (if (u.getReg .x6 == 0#64) = true then u.setPC (u.pc+32) else u.setPC (u.pc+4)) = some w
    simp only [ru,beq_iff_eq,eq,pu,w,BitVec.add_assoc]
    split <;> rfl
  have gw : RegsPreserved [.x6] s w := gu
  have mw : ∀ q, w.getMem q = s.getMem q := mu
  have pw : w.pc = if k = 0 then pc+36 else pc+8 := rfl
  by_cases hk0 : k = 0
  · simp only [if_pos hk0] at pw ⊢
    exact ⟨w,run.trans br,pw,by rw [← (show k = h by omega)]; exact ru,
      fun r hr => gw r (fun e => hr (by simp_all only [List.mem_cons,List.mem_nil_iff,or_false]; tauto)),mw⟩
  simp only [if_neg hk0] at pw ⊢
  obtain ⟨x,rx,px,x7,gx,mx⟩ := tail_ptr hc w pw eb (k-1) ((gw _ (by decide)).trans base)
    (by rw [Nat.sub_add_cancel (by omega)]; exact ru)
  have hf2 : fetch im x = some (.base (.SW .x7 .x15 20)) :=
    (CodeAt.fetch_at hc 7 0x00f3aa23#32 rfl x px).trans rfl
  have gx' : RegsPreserved [.x6,.x7,.x29] s x := gw.trans gx (by decide) (by decide)
  obtain ⟨y,ry,py,gy,sy⟩ := storeWord x hf2 (p := linkAddr eb k) (by rw [x7]; exact bv_ofNat_add _ 20)
    ((gx' _ (by decide)).trans idx) (by unfold linkAddr; omega) (by unfold linkAddr; omega)
  rw [px,BitVec.add_assoc] at py
  have hf3 : fetch im y = some (.base (.LHU .x6 .x28 0)) :=
    (CodeAt.fetch_at hc 8 0x000e5303#32 rfl y py).trans rfl
  obtain ⟨t,rt,pt,ht,gt,mt⟩ := loadHalf y hf3 (a := p)
    (by rw [gy,gx' _ (by decide),ptr]; exact BitVec.add_zero _) (by omega) (by omega)
  refine ⟨t,(((run.trans br).trans rx).trans ry).trans rt,by rw [pt,py,BitVec.add_assoc]; rfl,
    ?_, (show RegsPreserved [.x6,.x7,.x29] s y from fun r hr => (gy r).trans (gx' r hr)).trans gt
      (by decide) (by decide),sy.frame (fun q => (mx q).trans (mw q)) mt⟩
  rw [ht,sy.1 _ (by omega) (by omega),if_neg (by unfold linkAddr; omega),
    if_neg (by unfold linkAddr; omega),← head]
  simp only [MachineState.getHalfword,mx,mw]

private theorem fld_half (s : MachineState) (eb i : Nat)
    (ea : eb % 8 = 0) (hz : eb+24*i+24 ≤ MEMORY_BYTES) :
    fld 32 s eb i = (s.getHalfword (BitVec.ofNat 64 (eb+24*i+20))).toNat := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have ha := bv_ofNat_toNat_of_lt (show eb+24*i+20 < 2^64 by omega)
  have he : alignToDword (BitVec.ofNat 64 (eb+24*i+20)) = BitVec.ofNat 64 (eb+24*i+16) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, ha,bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [MachineState.getHalfword, he, byteOffset_eq, ha,show (eb+24*i+20)%8 = 4 by omega]
  simp [extractHalfword, fld, lw, Nat.shiftRight_eq_div_pow]


def Entries (s : MachineState) (eb : Nat) (es : List PEnt) : Prop :=
  EntsAt s eb es ∧ ∀ i < es.length, fld 48 s eb i = 0

def Payload (s t : MachineState) (eb n : Nat) : Prop :=
  ∀ i < n, t.getMem (BitVec.ofNat 64 (eb+24*i)) = s.getMem (BitVec.ofNat 64 (eb+24*i)) ∧
    t.getMem (BitVec.ofNat 64 (eb+24*i+8)) = s.getMem (BitVec.ofNat 64 (eb+24*i+8)) ∧
    lw t eb i % 2^32 = lw s eb i % 2^32 ∧ (fld 48 s eb i = 0 → fld 48 t eb i = 0)

theorem Payload.entries {s t : MachineState} {eb n : Nat} {es : List PEnt}
    (h : Payload s t eb n) (le : es.length ≤ n) (e : Entries s eb es) :
    Entries t eb es := by
  constructor
  · intro i hi
    obtain ⟨a,b,c,_⟩ := h i (by omega)
    simp only [EntAt,Val,a,b,c]
    exact e.1 i hi
  · exact fun i hi => (h i (by omega)).2.2.2 (e.2 i hi)

theorem Payload.trans {s t u : MachineState} {eb n : Nat}
    (h : Payload s t eb n) (g : Payload t u eb n) : Payload s u eb n := by
  intro i hi
  obtain ⟨a,b,c,d⟩ := h i hi
  obtain ⟨a',b',c',d'⟩ := g i hi
  exact ⟨a'.trans a,b'.trans b,c'.trans c,d' ∘ d⟩

theorem payload_of_mem {s t : MachineState} {eb n : Nat}
    (h : ∀ a, eb ≤ a → a < eb+24*n →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : Payload s t eb n := by
  intro i hi
  unfold fld lw
  rw [h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega)]
  exact ⟨rfl,rfl,rfl,id⟩

private theorem entryHalf (s : MachineState) (a d : Nat) (ha : a%8 = 0)
    (hz : a+8 ≤ MEMORY_BYTES) (hd : d < 4) :
    (s.getHalfword (BitVec.ofNat 64 (a+2*d))).toNat =
      (s.getMem (BitVec.ofNat 64 a)).toNat / 2^(16*d) % 65536 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have ha' := bv_ofNat_toNat_of_lt (show a+2*d < 2^64 by omega)
  have he : alignToDword (BitVec.ofNat 64 (a+2*d)) = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, ha',bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [MachineState.getHalfword, he, byteOffset_eq, ha',show (a+2*d)%8/2 = d by omega]
  simp [extractHalfword, Nat.shiftRight_eq_div_pow, Nat.mul_comm d 16]

private theorem patch_payload {s t : MachineState} {eb j k : Nat}
    (ea : eb%8 = 0) (hz : eb+24*(j+1) ≤ MEMORY_BYTES) (hj : j < 65535)
    (patch : Store s t (eb+24*k+20) (j+1)) : Payload s t eb (j+1) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  intro i hi
  let a := eb+24*i+16
  have aa : a%8 = 0 := by unfold a; omega
  have az : a+8 ≤ MEMORY_BYTES := by unfold a; omega
  have h (d : Nat) (hd : d < 4) := patch.1 (a+2*d) (by omega) (by omega)
  have h' (d : Nat) (hd : d < 4) := by
    have e := h d hd
    rw [entryHalf t a d aa az hd, entryHalf s a d aa az hd] at e
    exact e
  have h0 := h' 0 (by decide)
  have h1 := h' 1 (by decide)
  have h3 := h' 3 (by decide)
  dsimp only [a] at h0 h1 h3
  rw [if_neg (by omega), if_neg (by omega)] at h0 h1
  rw [if_neg (by omega)] at h3
  refine ⟨patch.2 _ ?_,patch.2 _ ?_,?_,?_⟩
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · unfold lw; omega
  · unfold fld lw; split at h3 <;> omega

theorem publish_data (hc : CodeAt im pc publishCode) (s : MachineState)
    (hp : s.pc = pc) (p eb j : Nat) (xs : List Nat)
    (pa : p % 4 = 0) (ea : eb % 8 = 0) (sep : eb+24*(j+1) ≤ p) (hz : p+4 ≤ MEMORY_BYTES)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 p) (base : s.getReg .x16 = BitVec.ofNat 64 eb)
    (idx : s.getReg .x15 = BitVec.ofNat 64 (j+1)) (hj : j < 65535)
    (q : Queue s p eb xs) (le : ∀ k ∈ xs, k < j) :
    ∃ t, Steps im s (if xs = [] then 7 else 13) (if xs = [] then 7 else 13) t ∧
      t.pc = pc+56 ∧ RegsPreserved [.x6,.x7,.x29] s t ∧
      MemEqOutside [(eb,eb+24*j),(p-p%8,p-p%8+8)] s t ∧ Publish s t p eb j ∧ Payload s t eb (j+1) := by
  let k := hd1 xs.reverse
  let h := hd1 xs
  have hk : k ≤ j := hd1_lt fun i hi => le i (List.mem_reverse.mp hi)
  have hh : h ≤ j := hd1_lt le
  have z (l : List Nat) : hd1 l = 0 ↔ l = [] := by cases l <;> simp [hd1]
  have z1 : k = 0 ↔ xs = [] := by simp [k,z]
  have z2 : h = 0 ↔ xs = [] := z xs
  obtain ⟨u,ru,pu,head,gu,mu⟩ := link_run hc s hp p eb j h k pa ea sep hz ptr base idx
    q.1 q.2.1 hk (z1.trans z2.symm)
  obtain ⟨v,rv,pv,v7,gv,mv⟩ := slot_pack hc u pu (j+1) h (by omega) (by omega)
    ((gu _ (by decide)).trans idx) head
  have gv' : RegsPreserved [.x6,.x7,.x29] s v := gu.trans gv (by decide) (by decide)
  have hf : fetch im v = some (.base (.SW .x28 .x7 0)) :=
    (CodeAt.fetch_at hc 13 0x007e2023#32 rfl v pv).trans rfl
  obtain ⟨t,rt,pt,gt,mt⟩ := storeWord v hf (p := p)
    (by rw [gv' _ (by decide),ptr]; exact BitVec.add_zero _) v7 pa hz
  have st := mt.frame (s := u) (t := t) mv (fun _ => rfl)
  have f (a : Nat) (ha : a%2 = 0) (az : a < MEMORY_BYTES) (lo : eb+24*j ≤ a) :
      (u.getHalfword (BitVec.ofNat 64 a)).toNat = (s.getHalfword (BitVec.ofNat 64 a)).toNat := by
    split at mu
    · rw [MachineState.getHalfword,mu]; rfl
    · rw [mu.1 a ha az,if_neg (by unfold linkAddr; omega),if_neg (by unfold linkAddr; omega)]
  refine ⟨t,?_,by rw [pt,pv,BitVec.add_assoc]; rfl,
    fun r hr => (gt r).trans (gv' r hr),?_,⟨?_,?_,?_,?_⟩,?_⟩
  · have step := (ru.trans rv).trans rt
    simp only [z1,z2] at step
    split <;> rename_i hl <;> simpa [hl] using step
  · intro a ha
    rw [st.2 a (ha (p-p%8,p-p%8+8) (by simp))]
    split at mu
    · exact mu a
    · have h' : a.toNat < eb ∨ eb+24*j ≤ a.toNat := ha (eb,eb+24*j) (by simp)
      apply mu.2
      unfold linkAddr
      omega
  · rw [st.1 p (by omega) (by omega),if_pos rfl,q.1]
    change _ = if h = 0 then j+1 else h
    split <;> omega
  · rw [st.1 _ (by omega) (by omega),if_neg (by omega),if_pos rfl]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by split <;> omega)]
    omega
  · intro a ha az lo far
    apply BitVec.eq_of_toNat_eq
    rw [st.1 a ha az,if_neg (by omega),if_neg (by omega),f a ha az (by omega)]
  · intro i hi
    rw [fld_half _ _ _ ea (by omega),fld_half s _ _ ea (by omega),q.2.1,
      st.1 _ (by omega) (by omega),if_neg (by omega),if_neg (by omega)]
    change _ = if k = i+1 then _ else _
    split at mu
    · rw [if_neg (by omega),MachineState.getHalfword,mu]; rfl
    · rw [mu.1 _ (by omega) (by omega)]
      unfold linkAddr
      split_ifs <;> omega

  · refine Payload.trans (t := u) ?_ (payload_of_mem ?_)
    · split at mu
      · exact payload_of_mem fun a _ _ => mu _
      · exact patch_payload ea (by omega) hj mu
    · intro a _ _
      have hm : MEMORY_BYTES = 2^24 := rfl
      apply st.2
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega

def readPublishCode := readCode ++ publishCode

theorem Queues.low {s u : MachineState} {b m side eb n : Nat} {es : List PEnt}
    (q : Queues s b m side eb es n) (lo : 0x700000 ≤ eb) (bound : eb+24*n ≤ b)
    (hi : b+8*m ≤ MEMORY_BYTES) (side2 : side < 2)
    (mem : ∀ a : Word, 0x700000 ≤ a.toNat → u.getMem a = s.getMem a) :
    Queues u b m side eb es n := by
  intro x hx
  have hm : MEMORY_BYTES = 2^24 := rfl
  have keep (d : Nat) (hd : d ≤ 2) :
      u.getHalfword (BitVec.ofNat 64 (slot b x side+d)) =
      s.getHalfword (BitVec.ofNat 64 (slot b x side+d)) := by
    rw [MachineState.getHalfword,mem]
    · rfl
    unfold slot
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨(congrArg BitVec.toNat (keep 0 (by decide))).trans (q x hx).1,
    (congrArg BitVec.toNat (keep 2 (by decide))).trans (q x hx).2.1,Chain.congr ?_ (q x hx).2.2⟩
  intro i hi'
  have := List.mem_range.mp (List.mem_filter.mp hi').1
  unfold fld lw
  rw [mem]
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem Publish.sibling {s t : MachineState} {b m side eb j x other n : Nat} {es : List PEnt}
    (w : Publish s t (slot b x side) eb j) (q : Queues s b m (1-side) other es n)
    (ba : b%8 = 0) (hi : b+8*m ≤ MEMORY_BYTES) (hs : side < 2)
    (be : eb+24*(j+1) ≤ b)
    (keep : ∀ i < n, fld 32 t other i = fld 32 s other i) :
    Queues t b m (1-side) other es n := by
  intro y hy
  have g (d : Nat) (hd : d = 0 ∨ d = 2) :
      t.getHalfword (BitVec.ofNat 64 (slot b y (1-side)+d)) =
      s.getHalfword (BitVec.ofNat 64 (slot b y (1-side)+d)) := by
    apply w.other <;> unfold slot <;> omega
  exact ⟨(congrArg BitVec.toNat (g 0 (Or.inl rfl))).trans (q y hy).1,
    (congrArg BitVec.toNat (g 2 (Or.inr rfl))).trans (q y hy).2.1,
    Chain.congr (fun i h => keep i (List.mem_range.mp (List.mem_filter.mp h).1)) (q y hy).2.2⟩

theorem read_publish_data (hc : CodeAt im pc readPublishCode) (s : MachineState) (hp : s.pc = pc)
    (a m b eb other : Nat) (hm : 0 < m) (hu : m ≤ 2^20)
    (ba : b%8 = 0) (hi : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (lo : 0x700000 ≤ eb) (lo' : 0x700000 ≤ other)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (X Y : List PEnt) (st nl nr : Nat)
    (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (he : st / 2 < if st % 2 = 0 then nl else nr)
    (par : s.getReg .x17 = BitVec.ofNat 64 (st%2))
    (ptr : s.getReg .x16 = BitVec.ofNat 64 eb) (idx : s.getReg .x15 = BitVec.ofNat 64 (st/2+1))
    (small : st/2 < 65535) (fresh : fld 32 s eb (st/2) = 0) :
    let es := if st%2 = 0 then X else Y
    let ds := if st%2 = 0 then Y else X
    let n := if st%2 = 0 then min (st/2) nr else min (st/2+1) nl
    let v := (es.getD (st/2) default).v
    let x := v.toNat % m
    let p := slot b x (st%2)
    eb+24*(st/2+1) ≤ b → other+24*(if st%2 = 0 then nr else nl) ≤ b →
    (eb+24*(st/2+1) ≤ other ∨ other+24*(if st%2 = 0 then nr else nl) ≤ eb) →
    Queues s b m (st%2) eb es (st/2) → Queues s b m (1-st%2) other ds n →
    InMerkle v ∨ m = 1 → s.getReg .x13 = nodeLo0 v → s.getReg .x14 = nodeLo1 v →
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (17+k) (29+k) t ∧ t.pc = pc+124 ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x17,.x28,.x29] s t ∧
      MemEqOutside [(a+24,a+40),(eb,eb+24*(st/2)),(p-p%8,p-p%8+8)] s t ∧
      Queues t b m (st%2) eb es (st/2+1) ∧ Queues t b m (1-st%2) other ds n ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a+24))) 1).toNat = (st+1)%2 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (a+24))) 0 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (a+24))) 0 ∧
      Payload s t eb (st/2+1) ∧
      ∃ xs, (extractWord32 (t.getMem (BitVec.ofNat 64 (a+32))) 0).toNat = hd1 xs ∧
        Chain 32 t other xs ∧ newP m (X.take nl) (Y.take nr) st = xs.map
          (fun k => if st%2 = 0 then (st/2,k) else (k,st/2)) := by
  intro es ds n v x p be be' sep own opp hv low high
  have mem : MEMORY_BYTES = 2^24 := rfl
  have ha := row.bound
  have hn : n ≤ if st%2 = 0 then nr else nl := by unfold n; split <;> omega
  have lt : x < m := Nat.mod_lt _ hm
  have bp : b ≤ p ∧ p+4 ≤ b+8*m ∧ p%4 = 0 := by unfold p slot; omega
  have ci : CodeAt im pc readCode := by
    have h := CodeAt.sub hc 0 17 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have cp : CodeAt im (pc+68) publishCode := CodeAt.sub hc 17 14 (by decide)
  obtain ⟨u,ru,pu,sel,par',cnt,gu,mu,xs,head,links,eq⟩ :=
    read_prefix ci s hp a m b other hm hu ba hi lo' (by omega) row base X Y st nl nr hl hr he
      par small opp hv low high
  have keep (q : Word) (hq : 0x700000 ≤ q.toNat) : u.getMem q = s.getMem q :=
    mu q (by simp; omega)
  have own' := own.low lo (by omega) hi (by omega) keep
  have opp' := opp.low lo' (by omega) hi (by omega) keep
  obtain ⟨t,rt,pt,gt,mt,write,data⟩ := publish_data cp u pu p eb (st/2) _ bp.2.2 ea (by omega)
    (by omega) sel ((gu _ (by decide)).trans ptr) ((gu _ (by decide)).trans idx)
    small (own' x lt) (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)
  have far (i : Nat) (hi' : i < if st%2 = 0 then nr else nl) :
      fld 32 t other i = fld 32 u other i := by
    unfold fld lw
    rw [mt]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have below (d : Nat) (hd : d ≤ 32) :
      t.getMem (BitVec.ofNat 64 (a+d)) = u.getMem (BitVec.ofNat 64 (a+d)) := by
    apply mt
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨t,_,by split <;> simp,ru.trans rt,by rw [pt,BitVec.add_assoc]; rfl,
    gu.trans gt (by decide) (by decide),?_,publish_queues ba (by omega) be hi hm own' ?_ write,
    write.sibling opp' ba hi (by omega) be (fun i h => far i (by omega)),
    by rw [below _ (by decide),par'],by rw [below _ (by decide),cnt],?_,xs,
    by rw [below _ (by decide),head],Chain.congr ?_ links,eq⟩
  · intro q h
    exact (mt q (fun r hr => h r (List.mem_cons_of_mem _ hr))).trans
      (mu q (fun r hr => h r (by simp only [List.mem_singleton] at hr; subst r; simp)))
  · unfold fld lw at fresh ⊢
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),fresh]
  · refine Payload.trans (payload_of_mem ?_) data
    intro a' h' z'
    apply keep
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro i h
    apply far
    have hh := mem_newP (b := m) (X := X.take nl) (Y := Y.take nr) (s := st)
      (p := if st%2 = 0 then (st/2,i) else (i,st/2)) (by rw [eq]; exact List.mem_map_of_mem h)
    split <;> rename_i h0 <;> simp [h0] at hh <;> omega



/-! Yukon P5a: `publishCode7` uses `x7` instead of `x29` in `tailPtr` so `pubSubCode` preserves `x29`
and returns via `jalr x0, 0(x29)`; `read_publish_split` runs `[jal x29, idx; jal x29, pub; jal x0, dst]`. -/

def publishCode7 : List (BitVec 32) := [
  0x002e5303#32, 0x02030063#32, 0x00131393#32, 0x006383b3#32, 0x00339393#32,
  0x007803b3#32, 0xfe838393#32, 0x00f3aa23#32, 0x000e5303#32,
  0x01079393#32, 0x0063e3b3#32, 0x00031463#32, 0x00f3e3b3#32, 0x007e2023#32]

def indexSubCode : List (BitVec 32) := indexCode ++ [0x000e8067#32]
def pubSubCode : List (BitVec 32) := headCode ++ stateCode ++ publishCode7 ++ [0x000e8067#32]

shrincs_block tailPtr7 := symRun {} ((publishCode7.drop 2).take 5) 0x1000#64 5

private theorem tail_ptr7 (hc : CodeAt im pc publishCode7) (s : MachineState)
    (hp : s.pc = pc+8) (eb k : Nat) (base : s.getReg .x16 = BitVec.ofNat 64 eb)
    (tail : s.getReg .x6 = BitVec.ofNat 64 (k+1)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ t.getReg .x7 = BitVec.ofNat 64 (eb+24*k) ∧
      RegsPreserved [.x7] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  refine ⟨_,symRun_reloc tailPtr7 rfl (CodeAt.sub hc 2 5 (by decide)) s hp trivial,
    (bv_reloc_pc0 _ 20).trans (BitVec.add_assoc ..),?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change s.getReg .x16 + (((s.getReg .x6 <<< 1) + s.getReg .x6) <<< 3) + 18446744073709551592#64 = _
  rw [tail,base,t24,bv_ofNat_add]
  rw [show eb + 24*(k+1) = eb+24*k+24 by omega, ← bv_ofNat_add, BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem slot_pack7 (hc : CodeAt im pc publishCode7) (s : MachineState)
    (hp : s.pc = pc+36) (j h : Nat) (hj : j < 65536) (hh : h < 65536)
    (idx : s.getReg .x15 = BitVec.ofNat 64 j) (head : s.getReg .x6 = BitVec.ofNat 64 h) :
    ∃ t, Steps im s (if h = 0 then 4 else 3) (if h = 0 then 4 else 3) t ∧
      t.pc = pc+52 ∧ t.getReg .x7 = BitVec.ofNat 64 (65536*j + if h = 0 then j else h) ∧
      RegsPreserved [.x7] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have step := symRun_reloc packSlot rfl (CodeAt.sub hc 9 3 (by decide)) s hp trivial
  let u := packSlot.res.st.toState s (packSlot.res.pc.eval s + (pc+36-4096#64))
  have g : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
  have mem : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have x7 : u.getReg .x7 = BitVec.ofNat 64 (65536*j+h) := by
    change (s.getReg .x15 <<< 16 ||| s.getReg .x6) = _; rw [idx,head,combine j h hj hh]
  have next : u.pc = if h = 0 then pc+48 else pc+52 := by
    simp only [u,SymState.toState_pc,packSlot.res,E.eval,CmpOp.eval,head,bne_iff_ne,ne_eq]
    have eq : BitVec.ofNat 64 h = 0#64 ↔ h = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    by_cases h0 : h = 0
    · rw [if_neg (by simp [h0]),if_pos h0]; exact (bv_reloc_pc0 _ 12).trans (BitVec.add_assoc ..)
    · rw [if_pos (mt eq.mp h0),if_neg h0]; exact (bv_reloc_pc0 _ 16).trans (BitVec.add_assoc ..)
  by_cases h0 : h = 0
  · subst h; rw [if_pos rfl] at next
    have st := symRun_reloc setHead rfl (CodeAt.sub hc 12 1 (by decide)) u next trivial
    refine ⟨_,step.trans st,(bv_reloc_pc0 _ 4).trans (BitVec.add_assoc ..),?_,
      g.trans (SymState.regsPreserved (clob := [.x7]) rfl u _) (by decide) (by decide),mem⟩
    change (u.getReg .x7 ||| u.getReg .x15) = BitVec.ofNat 64 (65536*j+j)
    rw [x7,g _ (by decide),idx,← combine j 0 hj (by decide)]; simpa using combine j j hj hj
  · simp only [if_neg h0] at next ⊢; exact ⟨u,step,next,x7,g,mem⟩

private theorem link_run7 (hc : CodeAt im pc publishCode7) (s : MachineState)
    (hp : s.pc = pc) (p eb j h k : Nat)
    (pa : p % 4 = 0) (ea : eb % 8 = 0) (sep : eb+24*(j+1) ≤ p) (hz : p+4 ≤ MEMORY_BYTES)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 p) (base : s.getReg .x16 = BitVec.ofNat 64 eb)
    (idx : s.getReg .x15 = BitVec.ofNat 64 (j+1))
    (head : (s.getHalfword (BitVec.ofNat 64 p)).toNat = h)
    (tail : (s.getHalfword (BitVec.ofNat 64 (p+2))).toNat = k)
    (hk : k ≤ j) (empty : k = 0 ↔ h = 0) :
    ∃ t, Steps im s (if k = 0 then 2 else 9) (if k = 0 then 2 else 9) t ∧
      t.pc = pc+36 ∧ t.getReg .x6 = BitVec.ofNat 64 h ∧ RegsPreserved [.x6,.x7] s t ∧
      (if k = 0 then ∀ q, t.getMem q = s.getMem q else Store s t (linkAddr eb k) (j+1)) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hf : fetch im s = some (.base (.LHU .x6 .x28 2)) :=
    (CodeAt.fetch_at hc 0 0x002e5303#32 rfl s (by simpa using hp)).trans rfl
  obtain ⟨u,run,pu,ru,gu,mu⟩ := loadHalf s hf (a := p+2)
    (by rw [ptr]; exact bv_ofNat_add _ 2) (by omega) (by omega)
  rw [tail] at ru; rw [hp] at pu
  have hf' : fetch im u = some (.base (.BEQ .x6 .x0 32)) :=
    (CodeAt.fetch_at hc 1 0x02030063#32 rfl u pu).trans rfl
  let w := u.setPC (if k = 0 then pc+36 else pc+8)
  have br : Steps im u 1 1 w := by
    have eq : BitVec.ofNat 64 k = 0#64 ↔ k = 0 := by
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    refine Steps.step hf' ?_ (Steps.refl _)
    change some (if (u.getReg .x6 == 0#64) = true then u.setPC (u.pc+32) else u.setPC (u.pc+4)) = some w
    simp only [ru,beq_iff_eq,eq,pu,w,BitVec.add_assoc]; split <;> rfl
  have gw : RegsPreserved [.x6] s w := gu
  have mw : ∀ q, w.getMem q = s.getMem q := mu
  have pw : w.pc = if k = 0 then pc+36 else pc+8 := rfl
  by_cases hk0 : k = 0
  · simp only [if_pos hk0] at pw ⊢
    exact ⟨w,run.trans br,pw,by rw [← (show k = h by omega)]; exact ru,
      fun r hr => gw r (fun e => hr (by simp_all)),mw⟩
  simp only [if_neg hk0] at pw ⊢
  obtain ⟨x,rx,px,x7,gx,mx⟩ := tail_ptr7 hc w pw eb (k-1) ((gw _ (by decide)).trans base)
    (by rw [Nat.sub_add_cancel (by omega)]; exact ru)
  have hf2 : fetch im x = some (.base (.SW .x7 .x15 20)) :=
    (CodeAt.fetch_at hc 7 0x00f3aa23#32 rfl x px).trans rfl
  have gx' : RegsPreserved [.x6,.x7] s x := gw.trans gx (by decide) (by decide)
  obtain ⟨y,ry,py,gy,sy⟩ := storeWord x hf2 (p := linkAddr eb k) (by rw [x7]; exact bv_ofNat_add _ 20)
    ((gx' _ (by decide)).trans idx) (by unfold linkAddr; omega) (by unfold linkAddr; omega)
  rw [px,BitVec.add_assoc] at py
  have hf3 : fetch im y = some (.base (.LHU .x6 .x28 0)) :=
    (CodeAt.fetch_at hc 8 0x000e5303#32 rfl y py).trans rfl
  obtain ⟨t,rt,pt,ht,gt,mt⟩ := loadHalf y hf3 (a := p)
    (by rw [gy,gx' _ (by decide),ptr]; exact BitVec.add_zero _) (by omega) (by omega)
  refine ⟨t,(((run.trans br).trans rx).trans ry).trans rt,by rw [pt,py,BitVec.add_assoc]; rfl,
    ?_, (show RegsPreserved [.x6,.x7] s y from fun r hr => (gy r).trans (gx' r hr)).trans gt
      (by decide) (by decide),sy.frame (fun q => (mx q).trans (mw q)) mt⟩
  rw [ht,sy.1 _ (by omega) (by omega),if_neg (by unfold linkAddr; omega),
    if_neg (by unfold linkAddr; omega),← head]
  simp only [MachineState.getHalfword,mx,mw]

theorem publish7_data (hc : CodeAt im pc publishCode7) (s : MachineState)
    (hp : s.pc = pc) (p eb j : Nat) (xs : List Nat)
    (pa : p % 4 = 0) (ea : eb % 8 = 0) (sep : eb+24*(j+1) ≤ p) (hz : p+4 ≤ MEMORY_BYTES)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 p) (base : s.getReg .x16 = BitVec.ofNat 64 eb)
    (idx : s.getReg .x15 = BitVec.ofNat 64 (j+1)) (hj : j < 65535)
    (q : Queue s p eb xs) (le : ∀ k ∈ xs, k < j) :
    ∃ t, Steps im s (if xs = [] then 7 else 13) (if xs = [] then 7 else 13) t ∧
      t.pc = pc+56 ∧ RegsPreserved [.x6,.x7] s t ∧
      MemEqOutside [(eb,eb+24*j),(p-p%8,p-p%8+8)] s t ∧ Publish s t p eb j ∧ Payload s t eb (j+1) := by
  let k := hd1 xs.reverse
  let h := hd1 xs
  have hk : k ≤ j := hd1_lt fun i hi => le i (List.mem_reverse.mp hi)
  have hh : h ≤ j := hd1_lt le
  have z (l : List Nat) : hd1 l = 0 ↔ l = [] := by cases l <;> simp [hd1]
  have z1 : k = 0 ↔ xs = [] := by simp [k,z]
  have z2 : h = 0 ↔ xs = [] := z xs
  obtain ⟨u,ru,pu,head,gu,mu⟩ := link_run7 hc s hp p eb j h k pa ea sep hz ptr base idx
    q.1 q.2.1 hk (z1.trans z2.symm)
  obtain ⟨v,rv,pv,v7,gv,mv⟩ := slot_pack7 hc u pu (j+1) h (by omega) (by omega)
    ((gu _ (by decide)).trans idx) head
  have gv' : RegsPreserved [.x6,.x7] s v := gu.trans gv (by decide) (by decide)
  have hf : fetch im v = some (.base (.SW .x28 .x7 0)) :=
    (CodeAt.fetch_at hc 13 0x007e2023#32 rfl v pv).trans rfl
  obtain ⟨t,rt,pt,gt,mt⟩ := storeWord v hf (p := p)
    (by rw [gv' _ (by decide),ptr]; exact BitVec.add_zero _) v7 pa hz
  have st := mt.frame (s := u) (t := t) mv (fun _ => rfl)
  have f (a : Nat) (ha : a%2 = 0) (az : a < MEMORY_BYTES) (lo : eb+24*j ≤ a) :
      (u.getHalfword (BitVec.ofNat 64 a)).toNat = (s.getHalfword (BitVec.ofNat 64 a)).toNat := by
    split at mu
    · rw [MachineState.getHalfword,mu]; rfl
    · rw [mu.1 a ha az,if_neg (by unfold linkAddr; omega),if_neg (by unfold linkAddr; omega)]
  refine ⟨t,?_,by rw [pt,pv,BitVec.add_assoc]; rfl,
    fun r hr => (gt r).trans (gv' r hr),?_,⟨?_,?_,?_,?_⟩,?_⟩
  · have step := (ru.trans rv).trans rt; simp only [z1,z2] at step
    split <;> rename_i hl <;> simpa [hl] using step
  · intro a ha; rw [st.2 a (ha (p-p%8,p-p%8+8) (by simp))]
    split at mu
    · exact mu a
    · have h' : a.toNat < eb ∨ eb+24*j ≤ a.toNat := ha (eb,eb+24*j) (by simp)
      apply mu.2; unfold linkAddr; omega
  · rw [st.1 p (by omega) (by omega),if_pos rfl,q.1]
    change _ = if h = 0 then j+1 else h; split <;> omega
  · rw [st.1 _ (by omega) (by omega),if_neg (by omega),if_pos rfl]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by split <;> omega)]; omega
  · intro a ha az lo far; apply BitVec.eq_of_toNat_eq
    rw [st.1 a ha az,if_neg (by omega),if_neg (by omega),f a ha az (by omega)]
  · intro i hi
    rw [fld_half _ _ _ ea (by omega),fld_half s _ _ ea (by omega),q.2.1,
      st.1 _ (by omega) (by omega),if_neg (by omega),if_neg (by omega)]
    change _ = if k = i+1 then _ else _
    split at mu
    · rw [if_neg (by omega),MachineState.getHalfword,mu]; rfl
    · rw [mu.1 _ (by omega) (by omega)]; unfold linkAddr; split_ifs <;> omega
  · refine Payload.trans (t := u) ?_ (payload_of_mem ?_)
    · split at mu
      · exact payload_of_mem fun a _ _ => mu _
      · exact patch_payload ea (by omega) hj mu
    · intro a _ _; have hm : MEMORY_BYTES = 2^24 := rfl
      apply st.2; rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem read_publish_split {idxSub pubSub dst : Word} {w1 w2 w3 : BitVec 32}
    {o1 o2 o3 : BitVec 21}
    (hc : CodeAt im pc [w1, w2, w3])
    (d1 : decodeInstruction w1 = some (.base (.JAL .x29 o1))) (t1 : pc+signExtend21 o1 = idxSub)
    (d2 : decodeInstruction w2 = some (.base (.JAL .x29 o2))) (t2 : (pc+4)+signExtend21 o2 = pubSub)
    (d3' : decodeInstruction w3 = some (.base (.JAL .x0 o3))) (t3 : (pc+8)+signExtend21 o3 = dst)
    (hidx : CodeAt im idxSub indexSubCode) (hpub : CodeAt im pubSub pubSubCode)
    (s : MachineState) (hp : s.pc = pc)
    (a m b eb other : Nat) (hm : 0 < m) (hu : m ≤ 2^20)
    (ba : b%8 = 0) (hi : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (lo : 0x700000 ≤ eb) (lo' : 0x700000 ≤ other)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (X Y : List PEnt) (st nl nr : Nat)
    (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (he : st / 2 < if st % 2 = 0 then nl else nr)
    (par : s.getReg .x17 = BitVec.ofNat 64 (st%2))
    (ptr : s.getReg .x16 = BitVec.ofNat 64 eb) (idx : s.getReg .x15 = BitVec.ofNat 64 (st/2+1))
    (small : st/2 < 65535) (fresh : fld 32 s eb (st/2) = 0) :
    let es := if st%2 = 0 then X else Y
    let ds := if st%2 = 0 then Y else X
    let n := if st%2 = 0 then min (st/2) nr else min (st/2+1) nl
    let v := (es.getD (st/2) default).v
    let x := v.toNat % m
    let p := slot b x (st%2)
    eb+24*(st/2+1) ≤ b → other+24*(if st%2 = 0 then nr else nl) ≤ b →
    (eb+24*(st/2+1) ≤ other ∨ other+24*(if st%2 = 0 then nr else nl) ≤ eb) →
    Queues s b m (st%2) eb es (st/2) → Queues s b m (1-st%2) other ds n →
    InMerkle v ∨ m = 1 → s.getReg .x13 = nodeLo0 v → s.getReg .x14 = nodeLo1 v →
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (22+k) (34+k) t ∧ t.pc = dst ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x17,.x28,.x29] s t ∧
      MemEqOutside [(a+24,a+40),(eb,eb+24*(st/2)),(p-p%8,p-p%8+8)] s t ∧
      Queues t b m (st%2) eb es (st/2+1) ∧ Queues t b m (1-st%2) other ds n ∧
      (extractWord32 (t.getMem (BitVec.ofNat 64 (a+24))) 1).toNat = (st+1)%2 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (a+24))) 0 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (a+24))) 0 ∧
      Payload s t eb (st/2+1) ∧
      ∃ xs, (extractWord32 (t.getMem (BitVec.ofNat 64 (a+32))) 0).toNat = hd1 xs ∧
        Chain 32 t other xs ∧ newP m (X.take nl) (Y.take nr) st = xs.map
          (fun k => if st%2 = 0 then (st/2,k) else (k,st/2)) := by
  intro es ds n v x p be be' sep own opp hv low high
  have mem : MEMORY_BYTES = 2^24 := rfl
  have ha := row.bound
  have hn : n ≤ if st%2 = 0 then nr else nl := by unfold n; split <;> omega
  have lt : x < m := Nat.mod_lt _ hm
  have bp : b ≤ p ∧ p+4 ≤ b+8*m ∧ p%4 = 0 := by unfold p slot; omega
  have ev_mask (w : Word) (hw : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
      simp [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, hw]
    | succ k => simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
  have ev4 : (pc+4) &&& ~~~1#64 = pc+4 :=
    ev_mask _ (by have := hc.2.1; rw [BitVec.toNat_add]; simp; omega)
  have ev8 : (pc+8) &&& ~~~1#64 = pc+8 :=
    ev_mask _ (by have := hc.2.1; rw [BitVec.toNat_add]; simp; omega)
  have jal29 {u : MachineState} {w : BitVec 32} {off : BitVec 21} (h : fetch im u = some (.base (.JAL .x29 off))) :
      Steps im u 1 1 ((u.setReg .x29 (u.pc+4#64)).setPC (u.pc+signExtend21 off)) := by
    have hs : ordinaryStep u (.base (.JAL .x29 off)) =
        some ((u.setReg .x29 (u.pc+4#64)).setPC (u.pc+signExtend21 off)) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr]
    exact Steps.step h hs (Steps.refl _)
  have ret29 {b' : Word} {cd : List (BitVec 32)} (hcd : CodeAt im b' cd) (ix : Nat)
      (hw : cd[ix]? = some 0x000e8067#32) (u : MachineState) (hpu : u.pc = b'+BitVec.ofNat 64 (4*ix)) :
      Steps im u 1 1 (u.setPC (u.getReg .x29 &&& ~~~1#64)) := by
    have hf : fetch im u = some (.base (.JALR .x0 .x29 0#12)) := by
      rw [CodeAt.fetch_at hcd ix _ hw u hpu]; rfl
    have hs : ordinaryStep u (.base (.JALR .x0 .x29 0#12)) =
        some (u.setPC (u.getReg .x29 &&& ~~~1#64)) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
    exact Steps.step hf hs (Steps.refl _)
  -- 1. jal x29, idxSub -> indexCode -> jalr x0, 0(x29)
  have f1 : fetch im s = some (.base (.JAL .x29 o1)) :=
    (CodeAt.fetch_at hc 0 w1 rfl s (by simpa using hp)).trans d1
  let s1 := (s.setReg .x29 (s.pc+4#64)).setPC (s.pc+signExtend21 o1)
  have r1 : Steps im s 1 1 s1 := jal29 (w := w1) f1
  have ps1 : s1.pc = idxSub := by change s.pc+signExtend21 o1 = _; rw [hp]; exact t1
  have g1 : RegsPreserved [.x29] s s1 := setReg_regsPreserved (clob := [.x29]) (rd := .x29) (by decide) s _
  have ra1 : s1.getReg .x29 = pc+4 := by
    change (s.setReg .x29 (s.pc+4#64)).getReg .x29 = _; rw [MachineState.getReg_setReg_eq (by decide),hp]; rfl
  have ci : CodeAt im idxSub indexCode := by
    have h := CodeAt.sub hidx 0 13 (by decide)
    rwa [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h
  have row1 : RowAt s1 a m b := ⟨row.1, row.2, row.3, row.4, row.5⟩
  obtain ⟨s2,r2,ps2,oppS,ownS,g2,m2⟩ := index_run ci s1 ps1 a m b (st%2) hm hu (by omega) ba row1
    ((g1 _ (by decide)).trans base) ((g1 _ (by decide)).trans par) v hv
    ((g1 _ (by decide)).trans low) ((g1 _ (by decide)).trans high)
  have r3 := ret29 hidx 13 rfl s2 ps2
  let s3 := s2.setPC (s2.getReg .x29 &&& ~~~1#64)
  have ps3 : s3.pc = pc+4 := by change s2.getReg .x29 &&& ~~~1#64 = _; rw [g2 _ (by decide),ra1]; exact ev4
  have g13 : RegsPreserved [.x6,.x7,.x13,.x14,.x28,.x29] s s3 :=
    g1.trans g2 (by decide) (by decide)
  have m3 : ∀ q, s3.getMem q = s.getMem q := m2
  -- 2. jal x29, pubSub -> headCode ++ stateCode ++ publishCode7 -> jalr x0, 0(x29)
  have f4 : fetch im s3 = some (.base (.JAL .x29 o2)) :=
    (CodeAt.fetch_at hc 1 w2 rfl s3 ps3).trans d2
  let s4 := (s3.setReg .x29 (s3.pc+4#64)).setPC (s3.pc+signExtend21 o2)
  have r4 : Steps im s3 1 1 s4 := jal29 (w := w2) f4
  have ps4 : s4.pc = pubSub := by change s3.pc+signExtend21 o2 = _; rw [ps3]; exact t2
  have g4 : RegsPreserved [.x29] s3 s4 := setReg_regsPreserved (clob := [.x29]) (rd := .x29) (by decide) s3 _
  have ra2 : s4.getReg .x29 = pc+8 := by
    change (s3.setReg .x29 (s3.pc+4#64)).getReg .x29 = _
    rw [MachineState.getReg_setReg_eq (by decide),ps3,BitVec.add_assoc]; rfl
  have ch : CodeAt im pubSub headCode := by
    have h := CodeAt.sub hpub 0 1 (by decide)
    rwa [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h
  have cs : CodeAt im (pubSub+4) stateCode := CodeAt.sub hpub 1 3 (by decide)
  have cp : CodeAt im (pubSub+16) publishCode7 := CodeAt.sub hpub 4 14 (by decide)
  obtain ⟨s5,r5,ps5,head,g5,m5⟩ := head_run ch s4 ps4 _ ((g4 _ (by decide)).trans oppS)
    (by unfold slot; omega) (by unfold slot; omega)
  have m4 : ∀ q, s4.getMem q = s.getMem q := m3
  have eq5 : ∀ q, s5.getMem q = s.getMem q := fun q => (m5 q).trans (m4 q)
  have h16 : (s5.getReg .x7).toNat < 2^16 := by rw [head]; exact BitVec.isLt _
  have head : (s5.getReg .x7).toNat = (s.getHalfword (BitVec.ofNat 64 (slot b x (1-st%2)))).toNat := by
    simpa only [MachineState.getHalfword,m4] using head
  have g14 : RegsPreserved [.x6,.x7,.x13,.x14,.x28,.x29] s s4 :=
    g13.trans g4 (by decide) (by decide)
  have g15 : RegsPreserved [.x6,.x7,.x13,.x14,.x28,.x29] s s5 :=
    g14.trans g5 (by decide) (by decide)
  obtain ⟨u,r6,pu,first,next,cnt,g6,m6⟩ := state_run cs s5 ps5 a (st%2) row.align row.bound
    (by omega) ((g15 _ (by decide)).trans base) ((g15 _ (by decide)).trans par) h16
  have keep (q : Word) (hq : 0x700000 ≤ q.toNat) : u.getMem q = s.getMem q :=
    (m6 q (by simp; omega)).trans (eq5 q)
  have own' := own.low lo (by omega) hi (by omega) keep
  have opp' := opp.low lo' (by omega) hi (by omega) keep
  have g4u : RegsPreserved [.x7,.x17] s4 u := g5.trans g6 (by decide) (by decide)
  have gu : RegsPreserved [.x6,.x7,.x13,.x14,.x17,.x28,.x29] s u :=
    g15.trans g6 (by decide) (by decide)
  have u28 : u.getReg .x28 = BitVec.ofNat 64 p :=
    (g6 _ (by decide)).trans ((g5 _ (by decide)).trans ((g4 _ (by decide)).trans ownS))
  rw [BitVec.add_assoc] at pu
  obtain ⟨s7,r7,ps7,g7,m7,write,data⟩ := publish7_data cp u pu p eb (st/2) _ bp.2.2 ea (by omega)
    (by omega) u28 ((gu _ (by decide)).trans ptr) ((gu _ (by decide)).trans idx)
    small (own' x lt) (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)
  have r8 := ret29 hpub 18 rfl s7 (by rw [ps7,BitVec.add_assoc]; rfl)
  let s8 := s7.setPC (s7.getReg .x29 &&& ~~~1#64)
  have ps8 : s8.pc = pc+8 := by
    change s7.getReg .x29 &&& ~~~1#64 = _
    rw [g7 _ (by decide),g4u _ (by decide),ra2]; exact ev8
  -- 3. jal x0, dst
  have f9 : fetch im s8 = some (.base (.JAL .x0 o3)) :=
    (CodeAt.fetch_at hc 2 w3 rfl s8 ps8).trans d3'
  have step9 : ordinaryStep s8 (.base (.JAL .x0 o3)) = some (s8.setPC dst) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,ps8]
    exact congrArg s8.setPC t3
  have r9 : Steps im s8 1 1 (s8.setPC dst) := Steps.step f9 step9 (Steps.refl _)
  let t := s8.setPC dst
  have mt : ∀ q, t.getMem q = s7.getMem q := fun _ => rfl
  have mu : MemEqOutside [(a+24,a+40)] s u := fun q hq => (m6 q hq).trans (eq5 q)
  have far (i : Nat) (hi' : i < if st%2 = 0 then nr else nl) :
      fld 32 t other i = fld 32 u other i := by
    unfold fld lw; rw [mt,m7]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have below (d : Nat) (hd : d ≤ 32) :
      t.getMem (BitVec.ofNat 64 (a+d)) = u.getMem (BitVec.ofNat 64 (a+d)) := by
    rw [mt]; apply m7
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hq := opp _ lt
  have links : Chain 32 u other (inResidue m ds (List.range n) x) := by
    refine Chain.congr ?_ hq.2.2
    intro i hi'
    have il := List.mem_range.mp (List.mem_filter.mp hi').1
    have : i < 65536 := by unfold n at il; split at il <;> omega
    unfold fld lw; rw [m6,eq5]
    simp only [List.mem_singleton,forall_eq]
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have eqP := newP_read_mod (m := m) hl hr he
  have all := (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9
  have write' : Publish u t p eb (st/2) := ⟨write.1, write.2, write.3, write.4⟩
  refine ⟨t,if inResidue m es (List.range (st/2)) x = [] then 7 else 13,by split <;> simp,?_,rfl,
    gu.trans g7 (by decide) (by decide),?_,
    publish_queues ba (by omega) be hi hm own' ?_ write',
    write'.sibling opp' ba hi (by omega) be (fun i h => far i (by omega)),
    by rw [below _ (by decide),next]; omega,by rw [below _ (by decide),cnt,eq5],?_,
    inResidue m ds (List.range n) x,by rw [below _ (by decide),first,head,hq.1],
    Chain.congr ?_ links,eqP⟩
  · convert all using 1 <;> split <;> omega
  · intro q h
    rw [mt]
    exact (m7 q (fun r hr => h r (List.mem_cons_of_mem _ hr))).trans
      (mu q (fun r hr => h r (by simp only [List.mem_singleton] at hr; subst r; simp)))
  · unfold fld lw at fresh ⊢
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),fresh]
  · refine Payload.trans (payload_of_mem ?_) data
    intro a' h' z'; apply keep; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · intro i h
    apply far
    have hh := mem_newP (b := m) (X := X.take nl) (Y := Y.take nr) (s := st)
      (p := if st%2 = 0 then (st/2,i) else (i,st/2)) (by rw [eqP]; exact List.mem_map_of_mem h)
    split <;> rename_i h0 <;> simp [h0] at hh <;> omega

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed
