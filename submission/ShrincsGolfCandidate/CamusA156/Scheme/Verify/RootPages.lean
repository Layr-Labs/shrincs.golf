-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Verify
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.Upstream.Rv64Machine
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.Fts
attribute [local irreducible] verifyImage
def foldDigits : List Nat→ Nat
 | []=>0
 | x::xs=>x + 16 * foldDigits xs
def sampler (n : Nat) : Nat→ Nat→ List (List Nat)→ List (List Nat)
 | 0,_,_=>[]
 | k+1,i,xs=>xs.headD [] :: sampler n k (i+1) (xs.drop (slotRank n (i+1) - slotRank n i))
def consume (get : Word→ Nat→ Nat) (width : Nat) :
  Nat→ List Nat→ List (BitVec 8)→ Bool
 | _,[],_=>true
 | j,r::rs,bs =>
  ((get (bytesToWordLE (bs.take 8)) j == r) &&
   consume get width ((j+1)%width) rs (bs.drop (8*((j+1)/width))))
def halfRead (w : Word) (j : Nat):=(extractHalfword w j).toNat
def fullRead (w : Word) (j : Nat):=(extractWord32 w j).toNat
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.Fts
attribute [local irreducible] verifyImage
def pairs : List (Nat × Nat) :=
 (List.range 6).flatMap fun i=>(List.range (min 7 (15-i)+1)).map fun j=>(i,j)
def emitPair (g : Nat) (p : Nat × Nat) : List (List Nat) :=
 (rootSuff 2 4 (15-p.1-p.2) ((g+p.2)%2)).map (fun w=>p.1 :: p.2 :: w)
def countFast (n q : Nat) :=
 let counts := [(1, 0), (2, 2), (6, 4), (10, 10), (19, 16), (28, 28), (44, 40), (60, 60), (85, 80), (109, 110), (141, 138), (170, 172), (203, 202), (231, 234), (259, 260), (280, 284)]
 dpCell counts n q
def lengthPair (g : Nat) (p : Nat × Nat) :=
 countFast (15-p.1-p.2) ((g+p.2)%2)
def firstRows (g j : Nat):=((pairs.take j).map (lengthPair g)).sum
def rowsFrom (g j : Nat):=(pairs.drop j).flatMap (emitPair g)
def sizeRoot (g : Nat):=if g%2=0 then 5745 else 5754
def shift (g start : Nat):=648+8*((1+3264*g+start)/2)
def jumpBytes (off : Nat):=(fields 8 (verifyImageData.drop (off/512))).drop (off%512)
def page (g j start len : Nat) : Bool :=
 let n:=sizeRoot g
 let off:=firstRows g j
 let k:=slotRank n start
 (decide (off ≤ k) &&
  consume fullRead 2 ((1+3264*g)%2)
   ((sampler n len start ((rowsFrom g j).drop (k-off))).map foldDigits)
   (jumpBytes (shift g start)))
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.Fts
attribute [local irreducible] verifyImage
private theorem guardSuff_cons_eq (pos j par : Nat) (ws : List Nat) :
   (guardSuff pos (j :: ws) == par % 2) =
   (guardSuff (pos + 1) ws == (par + if pos % 2=1 then j else 0) % 2):=by
 have hlt : guardSuff (pos + 1) ws < 2:=by
   cases ws with
   | nil=>simp [guardSuff]
   | cons _ _=>simp only [guardSuff]; exact Nat.mod_lt _ (by decide)
 simp only [guardSuff]
 cases hb : (guardSuff (pos + 1) ws == (par + if pos % 2=1 then j else 0) % 2)
 · simp only [beq_eq_false_iff_ne] at hb ⊢
   omega
 · simp only [beq_iff_eq] at hb ⊢
   omega
private theorem rootSuff_succ (pos rem s par : Nat) :
   rootSuff pos (rem + 1) s par =
     (List.range (min (rootCap pos) s + 1)).flatMap fun j =>
       (rootSuff (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·):=by
 unfold rootSuff
 simp only [rootCaps,lexWords,List.filter_flatMap,List.filter_map]
 congr 1
 funext j
 congr 1
 apply List.filter_congr
 intro ws _
 simpa [Function.comp] using guardSuff_cons_eq pos j par ws
theorem grouped (g : Nat) : rootFullList g=pairs.flatMap (emitPair g):=by
 rw [rootFullList_eq_rootSuff,rootSuff_succ]
 unfold pairs
 rw [List.flatMap_assoc]
 change (List.range 6).flatMap _=_
 congr 1
 funext i
 rw [rootSuff_succ,List.map_flatMap,List.flatMap_map]
 congr 1
 funext j
 have hm : ((g + if 0%2=1 then i else 0)%2 + if (0+1)%2=1 then j else 0)%2=(g+j)%2:=by
  rw [if_neg (by decide),if_pos (by decide)];omega
 rw [hm,List.map_map]
 rfl
theorem count_two : ∀ n : Fin 16,∀ q : Fin 2,countFast n q=rootCount 2 4 n q:=by
 decide +kernel
theorem length_pair (g : Nat) (p : Nat × Nat) : (emitPair g p).length=lengthPair g p:=by
 rw [emitPair,List.length_map,rootSuff_length_eq_count _ _ _ _ (by omega)]
 exact (count_two ⟨15-p.1-p.2,by omega⟩ ⟨(g+p.2)%2,by omega⟩).symm
theorem full_size (g : Nat) : (rootFullList g).length=sizeRoot g:=by
 rw [rootFullList_length,sizeRoot]
 rcases (show g % 2=0∨g%2=1 by omega) with e|e
 · rw [if_pos e,e];exact root_class_sizes.1
 · rw [if_neg (by omega),e];exact root_class_sizes.2
theorem rows_tail (g j : Nat) :
  rowsFrom g j=(rootFullList g).drop (firstRows g j):=by
 have h : ((pairs.take j).flatMap (emitPair g)).length=firstRows g j:=by
  rw [List.length_flatMap,firstRows]
  exact congrArg List.sum (List.map_congr_left (fun p _=>length_pair g p))
 have split : rootFullList g =
   ((pairs.take j).flatMap (emitPair g)) ++ rowsFrom g j:=by
  unfold rowsFrom
  rw [← List.flatMap_append,List.take_append_drop,grouped]
 rw [split,← h,List.drop_left]
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.Fts
attribute [local irreducible] verifyImage
theorem shift_getD {α : Type} (xs : List α) (n i : Nat) (v : α) :
    (xs.drop n).getD i v=xs.getD (n+i) v:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
theorem sizeRoot_ge (g : Nat) : 3264 ≤ sizeRoot g := by unfold sizeRoot; split <;> decide
theorem sample_len (n k step : Nat) (xs : List (List Nat)) :
  (sampler n k step xs).length=k:=by
 induction k generalizing step xs with
 | zero=>rfl
 | succ k ih=>rw [sampler,List.length_cons,ih]
theorem sample_at (n k step r : Nat) (xs : List (List Nat)) (h : r<k) (hn : 3264 ≤ n) (hs : step+r < 3264) :
   (sampler n k step xs).getD r []=xs.getD (slotRank n (step+r)-slotRank n step) []:=by
 induction k generalizing step r xs with
 | zero=>omega
 | succ k ih =>
   cases r with
   | zero =>
     rw [sampler,List.getD_cons_zero,List.headD_eq_getD,Nat.add_zero,Nat.sub_self]
   | succ r =>
     rw [sampler,List.getD_cons_succ,ih _ _ _ (by omega) (by omega),shift_getD]
     have mid:=slotRank_le hn (a:=step) (c:=step+1) (by omega) (by omega)
     have far:=slotRank_le hn (a:=step+1) (c:=step+1+r) (by omega) (by omega)
     rw [show step + (r+1) = step+1+r by omega,
         show slotRank n (step+1)-slotRank n step+(slotRank n (step+1+r)-slotRank n (step+1)) =
            slotRank n (step+1+r)-slotRank n step by omega]
theorem packed_at (xs : List (List Nat)) (i : Nat) :
  (xs.map foldDigits).getD i 0=foldDigits (xs.getD i []):=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 cases xs[i]? <;> rfl
theorem consume_at (get : Word→ Nat→ Nat) (width : Nat) (hw : width=2∨width=4)
  (rs : List Nat) (bs : List (BitVec 8)) (j i : Nat)
  (hj : j<width) (hi : i<rs.length) (ok : consume get width j rs bs=true) :
  get (bytesToWordLE ((bs.drop (8*((j+i)/width))).take 8)) ((j+i)%width)=rs.getD i 0:=by
 induction rs generalizing bs j i with
 | nil=>simp at hi
 | cons r rs ih =>
  rw [consume,Bool.and_eq_true,beq_iff_eq] at ok
  cases i with
  | zero =>
   rw [Nat.add_zero,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.mul_zero,List.drop_zero,
     List.getD_cons_zero]
   exact ok.1
  | succ i =>
   have small : (j+1)%width < width:=Nat.mod_lt _ (by omega)
   have st:=ih _ _ i small (by simp only [List.length_cons] at hi;omega) ok.2
   rw [List.drop_drop] at st
   have z : 8*((j+1)/width)+8*(((j+1)%width+i)/width)=8*((j+(i+1))/width) ∧
     ((j+1)%width+i)%width=(j+(i+1))%width:=by
    rcases hw with rfl|rfl <;> omega
   rw [z.1,z.2] at st
   exact st
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.Fts
attribute [local irreducible] verifyImage
theorem field_prefix : ∀ i : Fin 156,((verifyImageData.take i).map Chunk.count).sum=512*i.val:=by
 decide +kernel
theorem within_bytes (n : Nat) (small : n < 156) :
  fields 8 (verifyImageData.drop n)=verifyImage.data.drop (512*n):=by
 have same : verifyImage.data=fields 8 (verifyImageData.take n) ++
   fields 8 (verifyImageData.drop n):=by
  unfold verifyImage unpack A156.Images.fields
  rw [← List.flatMap_append,List.take_append_drop]
 have len : (fields 8 (verifyImageData.take n)).length=512*n:=by
  rw [fields_length]
  exact field_prefix ⟨n,small⟩
 rw [same,← len,List.drop_left]
theorem jump_exact {off : Nat} (h : off < 79872) :
    jumpBytes off=verifyImage.data.drop off:=by
  rw [jumpBytes,within_bytes _ (by omega),List.drop_drop,Nat.div_add_mod]
def ExactRow (g : Nat) (i : Fin 3264) :=
 fullRead (bytesToWordLE ((verifyImage.data.drop
  (648 + 8*((1+3264*g+i.val)/2))).take 8)) ((1+3264*g+i.val)%2) =
  foldDigits (rootWord g i.val)
theorem page_at {g j start n : Nat} (hp : page g j start n=true)
    (hg : g < 2) (he : start%2=0) (i : Fin 3264) (low : start ≤ i.val)
    (high : i.val < start + n) : ExactRow g i:=by
  unfold page at hp
  dsimp only at hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at hp
  have step := consume_at fullRead 2 (.inl rfl) _ _ _ (i.val-start) (by omega)
    (by rw [List.length_map,sample_len];omega) hp.2
  have next:=slotRank_le (sizeRoot_ge g) low i.isLt
  rw [jump_exact (by unfold shift;omega),List.drop_drop,packed_at,
      sample_at _ _ _ _ _ (by omega) (sizeRoot_ge g) (by omega),rows_tail,shift_getD,shift_getD,
      show start+(i.val-start)=i.val by omega] at step
  have addr : shift g start + 8*(((1+3264*g)%2+(i.val-start))/2) =
      648 + 8*((1+3264*g+i.val)/2):=by unfold shift;omega
  have row : firstRows g j +
      (slotRank (sizeRoot g) start-firstRows g j+(slotRank (sizeRoot g) i.val-slotRank (sizeRoot g) start)) =
      slotRank (sizeRoot g) i.val:=by omega
  rw [addr,row,show ((1+3264*g)%2+(i.val-start))%2=(1+3264*g+i.val)%2 by omega] at step
  rw [ExactRow,rootWord_eq_getD,full_size]
  exact step
end A156.VerifyWalk.Ranks
end
