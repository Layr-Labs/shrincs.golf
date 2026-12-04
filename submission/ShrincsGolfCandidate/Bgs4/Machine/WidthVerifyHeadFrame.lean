import ShrincsGolfCandidate.Bgs4.Machine.WidthForestFrame
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHash
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme Codebook Images TablesAndCtrs CodebookHelpers WidthVerifyInterface

abbrev ranges : List (Nat × Nat) := [(0x1000,0x1040),(0x1240,0x1260),(0x1330,0x1340)]
abbrev Memory (s t : MachineState) := MemEqOutside ranges s t

theorem hashFrame {s t} (h : MemEqOutside [(0x1000,0x1040),(0x1240,0x1260)] s t) : Memory s t :=
  fun a ha=>h a (fun r hr => ha r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢;tauto))

theorem ranksFrame {s t} (h : MemEqOutside bgsExtractRanksMem s t) : Memory s t :=
  fun a ha=>h a (fun r hr => ha r (by simp only [bgsExtractRanksMem,List.mem_singleton] at hr;subst r;decide))

private theorem stable {s t : MachineState} (h : Memory s t) (a : Nat)
    (ok : a<4096 ∨ (0x1320≤a ∧ a<0x1330) ∨ (0x1340≤a ∧ a<0x20100)) :
    t.getMem (BitVec.ofNat 64 a)=s.getMem (BitVec.ofNat 64 a) := by
  apply h;intro r hr
  simp only [ranges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rcases hr with rfl|rfl|rfl <;> omega

theorem view {sig pk fs s t} (h : Memory s t) (v : HtInputs sig pk fs s) : HtInputs sig pk fs t := by
  refine ⟨v.rankValid,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi;rw [stable h _ (by omega)];exact v.key i hi
  · intro j i hi;have hj : j.val<184 := j.isLt
    rw [stable h _ (by omega)];exact v.lows j i hi
  · intro l hl;have hl4 : l<4 := hl
    have w (n : Nat) (hn : n<128) :
        t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128*l) + BitVec.ofNat 64 n)=
        s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128*l) + BitVec.ofNat 64 n) := by
      change t.getMem (BitVec.ofNat 64 11264 + BitVec.ofNat 64 (128*l) + BitVec.ofNat 64 n)=
        s.getMem (BitVec.ofNat 64 11264 + BitVec.ofNat 64 (128*l) + BitVec.ofNat 64 n)
      rw [bv_ofNat_add,bv_ofNat_add];exact stable h (11264+128*l+n) (by omega)
    have w0 := w 0 (by decide)
    simp only [BitVec.add_zero] at w0
    obtain ⟨a,b,c,d,e,f,g,i,j,k⟩ := v.ht l hl
    exact ⟨w0.trans a,(w 8 (by decide)).trans b,(w 16 (by decide)).trans c,(w 24 (by decide)).trans d,
      (w 32 (by decide)).trans e,(w 40 (by decide)).trans f,(w 48 (by decide)).trans g,
      (w 56 (by decide)).trans i,(w 64 (by decide)).trans j,(w 72 (by decide)).trans k⟩
  · intro j;have hj : j.val<4 := j.isLt
    rw [stable h _ (by omega)];exact v.ctrs j
  · intro i hi;unfold WidthEmit.atBit
    rw [stable h _ (by omega)];exact v.packed i hi
  · have mem := stable h 131104 (by decide)
    unfold WidthEmit.cursor
    rw [mem];exact v.cursor
  · intro i hi;unfold WidthEmit.atBit
    rw [stable h _ (by omega)];exact v.highs i hi

theorem lowTables {s t} (h : Memory s t) (cc : CCapTableAt s) (dp : BgsDpTableAt s) :
    CCapTableAt t ∧ BgsDpTableAt t := by
  have al : ∀ r ∈ ranges,r.1%8=0 ∧ r.2%8=0 := by decide
  constructor
  · intro j hj
    rw [h.getByte al _ (fun r hr=>by
      rw [show ADDR_CCAP=BitVec.ofNat 64 4896 by rfl,bv_ofNat_add,BitVec.toNat_ofNat]
      simp only [ranges,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> omega)]
    exact cc j hj
  · intro m hm r hr;have hr11 : r≤11 := hr
    rw [h.getHalfword al _ (fun b hb=>by
      rw [show ADDR_DP=BitVec.ofNat 64 5120 by rfl,bv_ofNat_add,BitVec.toNat_ofNat]
      simp only [ranges,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl <;> omega)]
    exact dp m hm r hr
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHead
