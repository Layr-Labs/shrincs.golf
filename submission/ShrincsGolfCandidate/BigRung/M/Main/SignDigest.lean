import ShrincsGolfCandidate.BigRung.M.Main.SignPrologue

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches tailDw)
open ShrincsGolfCandidate.BigRung.Spec

abbrev fieldsOf (d : BitVec 256) : Gen.DigestFields :=
  ⟨(digestIndex d).toNat, List.ofFn (digestChild d), List.ofFn (digestRank d)⟩

abbrev digestProg (R : BitVec 128) (msg : Message) :=
  search (digestInput R msg) frozen.parseDigest 0 (2 ^ frozen.dctrBits)

private theorem admit_bound (d : BitVec 256) : Dig.ADMIT.steps d ≤ 230 := by
  unfold Dig.ADMIT.steps; split <;> first | split <;> omega | omega

private theorem sum_bound {cost : ℕ → ℕ} {bound : ℕ} (h : ∀ n, cost n ≤ bound) (tries : ℕ) :
    (∑ j ∈ Finset.range tries, cost j) ≤ tries * bound := by
  calc _ ≤ ∑ _j ∈ Finset.range tries, bound := Finset.sum_le_sum fun j _ => h j
       _ = _ := by simp

theorem digest_bounded {image : Image} (B : DSearch.Blocks image) (H : Hash) (R : BitVec 128)
    (msg : Message) (s : MachineState) (pre : DSearch.Pre R msg s) (pc : s.pc = B.entry + 136)
    (ctr : s.getReg .x8 = 0) :
    ∃ t k cy, Reaches H image s t k cy (qtrace H (digestProg R msg)) ∧ k ≤ 2^33 ∧ cy ≤ 2^34 ∧
      ((eval H (digestProg R msg) = none ∧ LSearch.Fail (image := image) t) ∨
       ∃ n < DIGEST_CUTOFF, let d := H (digestInput R msg n)
         eval H (digestProg R msg) = some (n, fieldsOf d) ∧ Admissible d ∧ DSearch.Ok B H R msg s n t) := by
  have hd : DSearch.Head B s 0 s := ⟨pc, ctr, Nat.zero_le _, fun _ _ => rfl, fun _ _ => rfl⟩
  have kb j : DSearch.K H R msg j ≤ 246 := by
    unfold DSearch.K; have := admit_bound (H (DSearch.inp R msg j)); split <;> omega
  have cb j : DSearch.C H R msg j ≤ 375 := by
    unfold DSearch.C; have := admit_bound (H (DSearch.inp R msg j)); split <;> omega
  have cut : DIGEST_CUTOFF = 33554432 := rfl
  rcases DSearch.run B H R msg s pre s hd with ⟨reject,t,run,fail⟩ | ⟨n,hn,admit,reject,t,run,ok⟩
  · obtain ⟨value,trace⟩ := Search.spec_none H (digestInput R msg) frozen.parseDigest DIGEST_CUTOFF
      fun j hj => by rw [parseDigest_bridge, if_neg (show ¬ Admissible (H (digestInput R msg j)) from reject j hj)]
    refine ⟨t,_,_,run.of_eq rfl rfl ?_, ?_, ?_, .inl ⟨value,fail⟩⟩
    · exact trace.symm
    · have := sum_bound kb DIGEST_CUTOFF; omega
    · have := sum_bound cb DIGEST_CUTOFF; omega
  · obtain ⟨value,trace⟩ := Search.spec_some H (digestInput R msg) frozen.parseDigest DIGEST_CUTOFF n hn
      (fieldsOf (H (digestInput R msg n))) (by rw [parseDigest_bridge, if_pos (show Admissible (H (digestInput R msg n)) from admit)])
      fun j hj => by rw [parseDigest_bridge, if_neg (show ¬ Admissible (H (digestInput R msg j)) from reject j hj)]
    refine ⟨t,_,_,run.of_eq rfl rfl trace.symm, ?_, ?_, .inr ⟨n,hn,value,admit,ok⟩⟩
    · have := sum_bound kb (n+1); omega
    · have := sum_bound cb (n+1); omega

theorem storeCounter {image : Image} (B : Blocks image) (H : Hash) (s : MachineState) (n : ℕ)
    (pc : s.pc = B.search.entry + 184) (ctr : s.getReg .x8 = BitVec.ofNat 64 n)
    (zero : tailDw s 0 = 0) :
    ∃ t, Reaches H image s t 20 20 [] ∧ t.pc = B.search.entry + 200 ∧ t.getReg .x8 = 0 ∧
      t.getReg .x2 = s.getReg .x2 ∧ tailDw t 0 = BitVec.ofNat 64 n ∧
      ∀ a, a ≠ 5328 → t.getMem a = s.getMem a := by
  obtain ⟨u,steps,pc₁,link,val,pos,sp,mem⟩ := B.callPut s pc
  have hp : Lib.PUTBITS.pos u = 0 := by rw [Lib.PUTBITS.pos,pos]; rfl
  have pre : Lib.PUTBITS.Pre u := ⟨by rw [hp]; decide, by rw [link]; exact B.even196⟩
  obtain ⟨v,run,ret,post⟩ := (Lib.PUTBITS.contract B.put H).call (Reaches.of_steps steps) pc₁ pre
  rw [link] at ret
  obtain ⟨t,steps₂,pc₂,ix,sp₂,mem₂⟩ := B.firstTree v ret
  have dw0 := post.dw0; have dw1 := post.dw1
  rw [hp,val,ctr] at dw0 dw1
  have z : tailDw u 0 = 0 := (mem 5328).trans zero
  have overshift (w : Word) : ((w >>> 1) >>> (63 : ℕ)) = 0 :=
    (BitVec.shiftRight_add w 1 63).symm.trans (BitVec.ushiftRight_eq_zero (by decide))
  have zo (w : Word) : (0 : Word) ||| w = w := BitVec.zero_or
  have oz (w : Word) : w ||| (0 : Word) = w := BitVec.or_zero
  simp only [Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.zero_add, BitVec.shiftLeft_zero,
    z, zo, overshift, oz] at dw0 dw1
  refine ⟨t,(run.trans (Reaches.of_steps steps₂)).of_eq rfl rfl rfl,pc₂,ix,?_,(mem₂ 5328).trans dw0,?_⟩
  · rw [sp₂,post.regs _ (by decide),sp]
  · intro a ha; rw [mem₂]; by_cases h : a = 5336
    · subst a; exact dw1.trans (mem _)
    · rw [post.frame,mem]; all_goals rwa [hp]

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.digest_bounded
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.storeCounter
