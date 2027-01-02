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
 | k+1,i,xs=>xs.headD [] :: sampler n k (i+1) (xs.drop ((i+1)*n/9306 - i*n/9306))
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
 (List.range 9).flatMap fun i=>(List.range (min 8 (17-i)+1)).map fun j=>(i,j)
def emitPair (g : Nat) (p : Nat × Nat) : List (List Nat) :=
 (rootSuff 2 4 (17-p.1-p.2) ((g+p.2)%2)).map (fun w=>p.1 :: p.2 :: w)
def countFast (n q : Nat) :=
 let counts := [(1, 0), (2, 2), (6, 4), (10, 10), (19, 16), (28, 28), (44, 40), (60, 60), (85, 80), (108, 108), (138, 132), (162, 162), (191, 184), (210, 210), (232, 224), (240, 240), (249, 240), (240, 240)]
 dpCell counts n q
def lengthPair (g : Nat) (p : Nat × Nat) :=
 countFast (17-p.1-p.2) ((g+p.2)%2)
def firstRows (g j : Nat):=((pairs.take j).map (lengthPair g)).sum
def rowsFrom (g j : Nat):=(pairs.drop j).flatMap (emitPair g)
def sizeRoot (g : Nat):=if g%2=0 then 9306 else 9306
def jumpBytes (off : Nat):=(fields 8 (verifyImageData.drop (off/512))).drop (off%512)

/-- Word at data index i, read from the enclosing image chunk. -/
def bookCell (i : Nat) : Word :=
 BitVec.ofNat 64 (((verifyImageData[i/64]?).map Chunk.value).getD 0 >>> (64*(i%64)))
def bookSlot (a : Word) := (a.toNat - 0xfea560) / 8
def bookWord (a : Word) := bookCell (bookSlot a)
def bookHalf (a : Word) : Word :=
 (extractHalfword (bookWord a) (byteOffset a / 2)).zeroExtend 64
def bookValid (a : Word) (width : Nat) : Bool :=
 accessValid a width && (decide (0xfea560 ≤ a.toNat) && decide (bookSlot a < 1856))
def selectorAt (r : Word) : Word := ((r >>> (3:Nat)) <<< (1:Nat)) + 0xfea7f8#64
def pairAt (r : Word) : Word :=
 ((bookHalf (selectorAt r) + r) &&& 0xfffffffffffffff8#64) + 0xfe4000#64
def suffixAt (r : Word) : Word :=
 (r <<< (1:Nat)) + (bookWord (pairAt r) >>> (8:Nat))
def rejoin (r : Word) : Word :=
 (bookHalf (suffixAt r) <<< (8:Nat)) + (bookWord (pairAt r) &&& 255#64)
def bookOK (r ans : Word) : Bool :=
 bookValid (selectorAt r) 2 && (bookValid (pairAt r) 8 &&
 (bookValid (suffixAt r) 2 && (rejoin r == ans)))
def testRows : Nat → List Nat → Bool
 | _, [] => true
 | pos, v::vs => bookOK (BitVec.ofNat 64 pos) (BitVec.ofNat 64 v) && testRows (pos+1) vs
def page (g j start len : Nat) : Bool :=
 let n:=sizeRoot g
 let off:=firstRows g j
 let k:=start*n/9306
 (decide (off ≤ k) &&
  testRows (9306*g+start) ((sampler n len start ((rowsFrom g j).drop (k-off))).map foldDigits))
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
     (List.range (min 8 s + 1)).flatMap fun j =>
       (rootSuff (pos + 1) rem (s - j) ((par + if pos % 2=1 then j else 0) % 2)).map (j :: ·):=by
 unfold rootSuff
 simp only [List.replicate_succ,lexWords,List.filter_flatMap,List.filter_map]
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
 change (List.range 9).flatMap _=_
 congr 1
 funext i
 rw [rootSuff_succ,List.map_flatMap,List.flatMap_map]
 congr 1
 funext j
 have hm : ((g + if 0%2=1 then i else 0)%2 + if (0+1)%2=1 then j else 0)%2=(g+j)%2:=by
  rw [if_neg (by decide),if_pos (by decide)];omega
 rw [hm,List.map_map]
 rfl
theorem count_two : ∀ n : Fin 18,∀ q : Fin 2,countFast n q=rootCount 2 4 n q:=by
 decide +kernel
theorem length_pair (g : Nat) (p : Nat × Nat) : (emitPair g p).length=lengthPair g p:=by
 rw [emitPair,List.length_map,rootSuff_length_eq_count _ _ _ _ (by omega)]
 exact (count_two ⟨17-p.1-p.2,by omega⟩ ⟨(g+p.2)%2,by omega⟩).symm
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
theorem index_mono (n : Nat) {a b : Nat} (h : a ≤ b) : a*n/9306 ≤ b*n/9306 :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n h)
theorem sample_len (n k step : Nat) (xs : List (List Nat)) :
  (sampler n k step xs).length=k:=by
 induction k generalizing step xs with
 | zero=>rfl
 | succ k ih=>rw [sampler,List.length_cons,ih]
theorem sample_at (n k step r : Nat) (xs : List (List Nat)) (h : r<k) :
   (sampler n k step xs).getD r []=xs.getD ((step+r)*n/9306-step*n/9306) []:=by
 induction k generalizing step r xs with
 | zero=>omega
 | succ k ih =>
   cases r with
   | zero =>
     rw [sampler,List.getD_cons_zero,List.headD_eq_getD,Nat.add_zero,Nat.sub_self]
   | succ r =>
     rw [sampler,List.getD_cons_succ,ih _ _ _ (by omega),shift_getD]
     have mid:=index_mono n (a:=step) (b:=step+1) (by omega)
     have far:=index_mono n (a:=step+1) (b:=step+1+r) (by omega)
     rw [show step + (r+1) = step+1+r by omega,
         show (step+1)*n/9306-step*n/9306+((step+1+r)*n/9306-(step+1)*n/9306) =
            (step+1+r)*n/9306-step*n/9306 by omega]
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
set_option maxHeartbeats 18000000 in
private theorem cells_checked : ∀ q : Fin 29, ∀ j : Fin 64,
 bookCell (64*q.val+j.val) = bytesToWordLE ((jumpBytes (8*(64*q.val+j.val))).take 8) := by
 decide +kernel

theorem cell_word (i : Nat) (hi : i < 1856) :
 bookCell i = bytesToWordLE ((verifyImage.data.drop (8*i)).take 8) := by
 rw [← jump_exact (by omega)]
 have h := cells_checked ⟨i/64,by omega⟩ ⟨i%64,by omega⟩
 change bookCell (64*(i/64)+i%64) = bytesToWordLE ((jumpBytes (8*(64*(i/64)+i%64))).take 8) at h
 rw [Nat.div_add_mod i 64] at h
 exact h

theorem testRows_at (xs : List Nat) (pos n : Nat)
    (hi : n < xs.length) (h : testRows pos xs = true) :
    bookOK (BitVec.ofNat 64 (pos+n)) (BitVec.ofNat 64 (xs.getD n 0)) = true := by
 induction xs generalizing pos n with
 | nil => simp at hi
 | cons x xs ih =>
   rw [testRows,Bool.and_eq_true] at h
   cases n with
   | zero => rw [Nat.add_zero,List.getD_cons_zero]; exact h.1
   | succ n =>
     rw [List.getD_cons_succ,show pos+n.succ=pos+1+n by omega]
     exact ih _ _ (by simp only [List.length_cons] at hi; omega) h.2

def ExactRow (g : Nat) (i : Fin 9306) :=
 bookOK (BitVec.ofNat 64 (9306*g+i.val))
  (BitVec.ofNat 64 (foldDigits (rootWord g i.val))) = true

theorem page_at {g j start n : Nat} (hp : page g j start n=true)
    (_hg : g < 2) (_he : start%2=0) (i : Fin 9306) (low : start ≤ i.val)
    (high : i.val < start + n) : ExactRow g i:=by
  unfold page at hp
  dsimp only at hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at hp
  have step := testRows_at _ _ (i.val-start)
    (by rw [List.length_map,sample_len];omega) hp.2
  have next:=index_mono (sizeRoot g) low
  rw [packed_at,sample_at _ _ _ _ _ (by omega),rows_tail,shift_getD,shift_getD,
      show start+(i.val-start)=i.val by omega] at step
  have row : firstRows g j +
      (start*sizeRoot g/9306-firstRows g j+(i.val*sizeRoot g/9306-start*sizeRoot g/9306)) =
      i.val*sizeRoot g/9306:=by omega
  rw [row,show 9306*g+start+(i.val-start)=9306*g+i.val by omega] at step
  rw [ExactRow,rootWord_eq_getD,full_size]
  exact step
end A156.VerifyWalk.Ranks
end
