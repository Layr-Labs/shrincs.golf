import ShrincsGolfCandidate.Bgs4.Machine.WidthInitRun
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthInit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def frameWords : List Word := [3040,3048,3056,4944,4952,4960,4968,4976,131072,131080,131088,131096,131104]

theorem prepared_frame (s : MachineState) (x : Word) (outside : x ∉ frameWords) :
    (prepared s).getMem x = s.getMem x := by
  apply Result.toState_getMem_frame
  intro kv hk he
  apply outside
  have inside : save.res.st.mem.all (fun kv => kv.1.base.isNone && frameWords.contains kv.1.off) = true := by decide
  have info := List.all_eq_true.mp inside kv hk
  simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.contains_iff_mem] at info
  rw [he]
  simpa [Addr.eval,info.1] using info.2

theorem write_frame (s : MachineState) (x : Word) (h : x ∉ ([4952,4960,4968,4976] : List Word)) :
    (write.res.toState s).getMem x=s.getMem x := by
  apply Result.toState_getMem_frame
  intro kv hk he
  apply h
  rw [he]
  have h := List.mem_map_of_mem (f:=fun kv : Addr × E => kv.1.eval s) hk
  change kv.1.eval s ∈ [4976,4968,4960,4952] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem output_frame (s : MachineState) (x : Word) (outside : x ∉ frameWords) :
    (output s).getMem x = s.getMem x := by
  apply (write_frame (pass2 s) x _).trans (prepared_frame s x outside)
  intro h
  apply outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem invalid_frame (s : MachineState) (x : Word) (outside : x ∉ frameWords) :
    (invalid s).getMem x = s.getMem x := prepared_frame s x outside

def copied (old src : Word) : Word := old &&& 0xffffff0000000000 ||| (src &&& 0xffffffffff)

theorem saved_last (s : MachineState) : (prepared s).getMem 131096 = copied (s.getMem 131096) (s.getMem 3064) := by
  change StoreKind.b.merge (StoreKind.w.merge (s.getMem 131096) 0 (s.getMem 3064)) 4 ((s.getMem 3064) >>> 32) = _
  simp only [StoreKind.merge,replaceWord32,replaceByte,copied]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth,BitVec.truncate_eq_setWidth]
  interval_cases i <;> simp

theorem word_ht (s : MachineState) (i : Fin 4) :
    (output s).getMem (4952+BitVec.ofNat 64 (8*i.val)) =
      htWord i (s.getMem 3056) (copied (s.getMem 131096) (s.getMem 3064)) (gaps (rankWord (s.getMem 3064))) := by
  have write_reg (t : MachineState) (j : Fin 4) : (write.res.toState t).getMem (4952+BitVec.ofNat 64 (8*j.val)) =
    htWord j (t.getMem 131088) (t.getMem 131096) (t.getReg .x5) := by fin_cases j <;> rfl
  rw [output,write_reg,nibbles,show (pass2 s).getMem 131088=s.getMem 3056 from rfl,
    show (pass2 s).getMem 131096=(prepared s).getMem 131096 from rfl,saved_last]

theorem low_counter (s : MachineState) :
    (output s).getMem 4944=fWord (s.getMem 3048) (s.getMem 3056) ∧
    (invalid s).getMem 4944=fWord (s.getMem 3048) (s.getMem 3056) := by exact ⟨rfl,rfl⟩

private theorem copied_bit (old r : Word) (i : Nat) (hi : i<40) :
    (copied old r).getLsbD i=r.getLsbD i := by
  simp only [copied,BitVec.getLsbD_or,BitVec.getLsbD_and]
  interval_cases i <;> simp

private theorem shifted_copy (old r : Word) (n : Nat) (hn : 24≤n) :
    copied old r <<< n = r <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  rw [copied_bit old r (i-n) (by omega)]

private theorem copied_ht (i : Fin 4) (q r n old : Word) :
    htWord i q (copied old r) n=htWord i q r n := by
  obtain ⟨i,hi⟩ := i
  interval_cases i
  · rfl
  · rfl
  · change ((q >>> 54 ||| ((copied old r <<< 55) >>> 45)) ||| _) = _
    rw [shifted_copy old r 55 (by decide)]
    rfl
  · change (((copied old r <<< 35) >>> 44) ||| _) = _
    rw [shifted_copy old r 35 (by decide)]
    rfl

theorem actual_ht (s : MachineState) (v : BitVec 113) (flags : BitVec 119) (padding : BitVec 24)
    (hq : s.getMem 3056=(wireWords padding v flags).extractLsb' 128 64)
    (hr : s.getMem 3064=(wireWords padding v flags).extractLsb' 192 64) (i : Fin 4) :
    (output s).getMem (4952+BitVec.ofNat 64 (8*i.val))=BitVec.ofNat 64 (ctr (WidthCounter.decoded v) i) := by
  have step := (word_ht s i).trans (copied_ht i _ _ _ _)
  apply step.trans
  rw [hq,hr,rank_spec,gaps_decode]
  exact ht_spec padding v flags i

end ShrincsGolfCandidate.Bgs4.Machine.WidthInit
