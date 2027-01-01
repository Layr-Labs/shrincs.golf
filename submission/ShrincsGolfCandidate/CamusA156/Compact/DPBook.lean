-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPPlan

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
open A156.Images A156.VerifyHT.Tables

theorem orig_len : orig.length = 25392 := by
  rw [orig,chunksToNats_length]
  decide +kernel

attribute [local irreducible] orig verifyImage

theorem head_len : head.length = 132 := by
  rw [head,List.length_append,List.length_take,Root.size,orig_len]
  rfl

theorem tail_len : tail.length = 58 := by
  rw [tail,List.length_take,List.length_drop,orig_len]
  rfl

theorem book_len : book.length = 25392 := by
  rw [book,List.length_append,head_len,List.length_append,List.length_replicate,
    List.length_drop,orig_len]

attribute [local irreducible] book head tail

theorem slice_len {p n : Nat} (h : p+n ≤ 25392) : (slice p n).length = n := by
  rw [slice,List.length_take,List.length_drop,book_len,Nat.min_eq_left (by omega)]

theorem old_at (k : Nat) (hk : k < orig.length) :
    bytesToWordLE ((verifyImage.data.drop (8*k)).take 8) = w orig[k] := by
  have u : verifyImageData.all (fun c => decide (c.count%8=0)) = true := by decide +kernel
  have ok : ∀ c ∈ verifyImageData, c.count % 8 = 0 :=
    fun c hc => of_decide_eq_true (List.all_eq_true.mp u _ hc)
  rw [verifyImage_data_eq]
  unfold orig at hk ⊢
  obtain ⟨x,a,_,b⟩ := fields_chunk_word verifyImageData ok k hk
  rw [List.getElem?_eq_getElem hk,Option.some.injEq] at a
  subst x
  exact b

theorem book_at (k : Nat) (hk : k < book.length) :
    expected k = w book[k] := by
  have u : k < 25392 := by rwa [book_len] at hk
  have o : k < orig.length := by rwa [orig_len]
  have a := head_len
  have b := Root.size
  have c : (orig.take 81).length = 81 := by rw [List.length_take,orig_len];rfl
  have f : (List.replicate 8060 (0:Nat)).length = 8060 := List.length_replicate ..
  unfold book at hk ⊢
  rw [expected]
  by_cases h : k < 81
  · rw [if_neg (by omega),List.getElem_append_left (by omega)]
    unfold head
    rw [
      List.getElem_append_left (by omega),List.getElem_take]
    exact old_at _ _
  by_cases j : k < 132
  · rw [if_pos (by omega),List.getElem_append_left (by omega)]
    unfold head
    rw [
      List.getElem_append_right (by omega),gap,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega),Option.getD_some]
    simp only [c]
  rw [List.getElem_append_right (by omega)]
  by_cases m : k < 8192
  · rw [if_pos (by omega),List.getElem_append_left (by omega),List.getElem_replicate,
      gap,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
  · rw [if_neg (by omega),List.getElem_append_right (by omega),List.getElem_drop,
      old_at k o]
    apply congrArg w
    apply show ∀ {i j : Nat} {hi : i < orig.length} {hj : j < orig.length}, i = j → orig[i] = orig[j] from fun e => by cases e; rfl
    all_goals omega

theorem drop_blocks (cs : List Chunk) (n : Nat)
    (size : n ≤ cs.length) (reg : (cs.take n).all (fun c => c.count == 512) = true) :
    chunksToNats (cs.drop n) = (chunksToNats cs).drop (64*n) := by
  induction n generalizing cs with
  | zero => simp
  | succ n ih =>
    cases cs with
    | nil => simp at size
    | cons c cs =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at size
      simp only [List.take_succ_cons,List.all_cons,Bool.and_eq_true,beq_iff_eq] at reg
      have h : (chunkNatsAux (c.count / 8) c.value).length = 64 := by
        rw [chunkNatsAux_length,reg.1]
      have z : (chunkNatsAux (c.count/8) c.value).drop (64*(n+1)) = [] := List.drop_eq_nil_of_le (by omega)
      rw [List.drop_succ_cons,ih cs size reg.2,chunksToNats,List.drop_append,
        z,List.nil_append,h,show 64*(n+1)-64=64*n by omega]

theorem drop_old (p : Nat) (h : 8192 ≤ p) : book.drop p = orig.drop p := by
  have u : (List.replicate 8060 (0:Nat)).length = 8060 := List.length_replicate ..
  have a := head_len
  rw [book,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,
    List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,List.drop_drop,
    show 8192+(p-head.length-(List.replicate 8060 (0:Nat)).length)=p by omega]

theorem fast_eq (p n : Nat) : fast p n = slice p n := by
  unfold fast
  split
  · rename_i hp
    have m : p/64 ≤ 396 := by omega
    have h : (verifyImageData.take 396).all (fun c => c.count == 512) = true := by decide +kernel
    have sub : (verifyImageData.take (p/64)).all (fun c => c.count == 512) = true := by
      refine List.all_eq_true.mpr fun c hc => List.all_eq_true.mp h _ ?_
      apply List.mem_of_mem_take (l:=verifyImageData.take 396) (i:=p/64)
      rw [List.take_take,Nat.min_eq_left m]
      exact hc
    have l : verifyImageData.length = 397 := by decide +kernel
    rw [drop_blocks _ _ (by omega) sub,List.drop_drop,show 64*(p/64)+p%64=p by omega,
      slice,drop_old p hp.1]
    unfold orig
    rfl
  · rfl

end DP
end A156.Compact
