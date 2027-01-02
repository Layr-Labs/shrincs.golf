-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Verify
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import Mathlib.Tactic.FinCases
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
section
namespace A156.VerifyHT.Tables
open ShrincsGolf RiscvZkvm.Rv64 A156.Images A156.Flow
def chunkNatsAux : Nat→ Nat→ List Nat
 | 0,_=>[]
 | m + 1,v=>(v % 0x10000000000000000) :: chunkNatsAux m (v / 0x10000000000000000)
def chunksToNats : List Chunk→ List Nat
 | []=>[]
 | c :: cs=>chunkNatsAux (c.count / 8) c.value ++ chunksToNats cs
theorem chunkNatsAux_length (m v : Nat) : (chunkNatsAux m v).length=m:=by
 induction m generalizing v with
 | zero=>rfl
 | succ m ih=>simp [chunkNatsAux,ih]
private theorem two64_eq : (0x10000000000000000 : Nat)=2 ^ 64:=by decide
theorem chunkNatsAux_getElem? (m v k : Nat) (hk : k < m) :
  (chunkNatsAux m v)[k]? = some ((v / 2 ^ (64 * k)) % 2 ^ 64):=by
 induction m generalizing v k with
 | zero=>exact False.elim (Nat.not_lt_zero k hk)
 | succ m ih =>
  cases k with
  | zero =>
   rw [chunkNatsAux,List.getElem?_cons_zero,Nat.mul_zero,Nat.pow_zero,Nat.div_one,two64_eq]
  | succ k =>
   rw [chunkNatsAux,List.getElem?_cons_succ,ih (v / 0x10000000000000000) k (Nat.lt_of_succ_lt_succ hk)]
   congr 1; congr 1
   rw [Nat.div_div_eq_div_mul,two64_eq,← Nat.pow_add,show 64 + 64 * k=64 * (k + 1) by omega]
theorem chunksToNats_length (cs : List Chunk) :
  (chunksToNats cs).length=(cs.map (fun c=>c.count / 8)).sum:=by
 induction cs with
 | nil=>rfl
 | cons c cs ih=>simp [chunksToNats,chunkNatsAux_length,ih]
private theorem bytesToWordLE_of_nat (v k : Nat) :
   bytesToWordLE ((List.range 8).map fun j=>BitVec.ofNat 8 (v >>> (8 * (8 * k + j)))) =
     BitVec.ofNat 64 ((v / 2 ^ (64 * k)) % 2 ^ 64):=by
 have hb : ∀ t : Nat,t < 8→
     ((BitVec.ofNat 8 (v >>> (8 * (8 * k + t)))).zeroExtend 64 <<< (BitVec.ofNat 64 (8 * t))).getLsbD
       = fun i=>decide (8 * t ≤ i∧i < 8 * t + 8) && v.testBit (64 * k + i):=by
   intro t ht
   funext i
   have hsh : (BitVec.ofNat 64 (8 * t)).toNat=8 * t:=by
     rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
   change ((BitVec.ofNat 8 (v >>> (8 * (8 * k + t)))).zeroExtend 64 <<< (BitVec.ofNat 64 (8 * t)).toNat).getLsbD i=_
   rw [hsh]
   simp only [BitVec.getLsbD_shiftLeft,BitVec.zeroExtend,BitVec.getLsbD_setWidth,
     BitVec.getLsbD_ofNat,Nat.testBit_shiftRight]
   by_cases h1 : i < 8 * t
   · simp [h1,show ¬ (8 * t ≤ i) by omega]
   · by_cases h2 : i < 8 * t + 8
     · have hsub : i - 8 * t < 8 := by omega
       have hsub64 : i - 8 * t < 64:=by omega
       have h64 : i < 64:=by omega
       have hsum : 8 * (8 * k + t) + (i - 8 * t)=64 * k + i:=by omega
       simp [h1,hsub,hsub64,h64,show 8 * t ≤ i by omega,h2,hsum]
     · have hsub : ¬ (i - 8 * t < 8) := by omega
       simp [h1,hsub,h2]
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [show List.range 8=[0,1,2,3,4,5,6,7] from rfl]
 simp only [bytesToWordLE,List.map_cons,List.map_nil,
   List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
   BitVec.getLsbD_or,BitVec.getLsbD_ofNat,Nat.testBit_mod_two_pow,
   Nat.testBit_div_two_pow,hi,decide_true,Bool.true_and]
 have h0 : ((BitVec.ofNat 8 (v >>> (8 * (8 * k + 0)))).zeroExtend 64).getLsbD i =
     (decide (0 ≤ i∧i < 8) && v.testBit (64 * k + i)):=by
   have:=congrFun (hb 0 (by decide)) i
   simpa [show BitVec.ofNat 64 (8 * 0)=0#64 from rfl] using this
 have h1:=congrFun (hb 1 (by decide)) i
 have h2:=congrFun (hb 2 (by decide)) i
 have h3:=congrFun (hb 3 (by decide)) i
 have h4:=congrFun (hb 4 (by decide)) i
 have h5:=congrFun (hb 5 (by decide)) i
 have h6:=congrFun (hb 6 (by decide)) i
 have h7:=congrFun (hb 7 (by decide)) i
 rw [h0]
 rw [show (8 : Word)=BitVec.ofNat 64 (8 * 1) from rfl,h1]
 rw [show (16 : Word)=BitVec.ofNat 64 (8 * 2) from rfl,h2]
 rw [show (24 : Word)=BitVec.ofNat 64 (8 * 3) from rfl,h3]
 rw [show (32 : Word)=BitVec.ofNat 64 (8 * 4) from rfl,h4]
 rw [show (40 : Word)=BitVec.ofNat 64 (8 * 5) from rfl,h5]
 rw [show (48 : Word)=BitVec.ofNat 64 (8 * 6) from rfl,h6]
 rw [show (56 : Word)=BitVec.ofNat 64 (8 * 7) from rfl,h7]
 rw [Nat.add_comm i (64 * k)]
 cases hv : v.testBit (64 * k + i)
 · simp
 · simp only [Bool.and_true]
   have hcov : ∀ m < 64,
       (decide (0 ≤ m∧m < 8) || decide (8 * 1 ≤ m∧m < 8 * 1 + 8) ||
         decide (8 * 2 ≤ m∧m < 8 * 2 + 8) || decide (8 * 3 ≤ m∧m < 8 * 3 + 8) ||
         decide (8 * 4 ≤ m∧m < 8 * 4 + 8) || decide (8 * 5 ≤ m∧m < 8 * 5 + 8) ||
         decide (8 * 6 ≤ m∧m < 8 * 6 + 8) || decide (8 * 7 ≤ m∧m < 8 * 7 + 8))=true:=by
     decide
   exact hcov i hi
private theorem drop_take_range_map {α : Type} (f : Nat→ α) (n off len : Nat) (h : off + len ≤ n) :
    (((List.range n).map f).drop off).take len=(List.range len).map (fun j=>f (off + j)):=by
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    simp only [List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_range]
theorem fields_chunk_word (cs : List Chunk) (h8 : ∀ c ∈ cs,c.count % 8=0)
   (k : Nat) (hk : k < (chunksToNats cs).length) :
   ∃ x,(chunksToNats cs)[k]? = some x∧x < 2 ^ 64 ∧
     bytesToWordLE (((fields 8 cs).drop (8 * k)).take 8)=BitVec.ofNat 64 x:=by
 induction cs generalizing k with
 | nil=>simp [chunksToNats] at hk
 | cons c cs ih =>
   have hc8 : c.count % 8=0:=h8 c (List.mem_cons_self ..)
   have hcs8 : ∀ c' ∈ cs, c'.count % 8 = 0 := fun c' hc' => h8 c' (List.mem_cons_of_mem c hc')
   simp only [chunksToNats,List.length_append,chunkNatsAux_length] at hk
   by_cases hlt : k < c.count / 8
   · refine ⟨(c.value / 2 ^ (64 * k)) % 2 ^ 64, ?_, Nat.mod_lt _ (by decide), ?_⟩
     · rw [chunksToNats, List.getElem?_append_left (by rw [chunkNatsAux_length]; exact hlt)]
       exact chunkNatsAux_getElem? (c.count / 8) c.value k hlt
     · unfold fields
       rw [List.flatMap_cons]
       have hlen : ((List.range c.count).map fun j=>BitVec.ofNat 8 (c.value >>> (8 * j))).length=c.count:=by
         simp
       rw [List.drop_append_of_le_length (by rw [hlen]; omega)]
       rw [List.take_append_of_le_length (by simp [hlen]; omega)]
       rw [drop_take_range_map (fun j=>BitVec.ofNat 8 (c.value >>> (8 * j))) c.count (8 * k) 8 (by omega)]
       exact bytesToWordLE_of_nat c.value k
   · have hk' : k - c.count / 8 < (chunksToNats cs).length := by omega
     obtain ⟨x,hx1,hx2,hx3⟩:=ih hcs8 (k - c.count / 8) hk'
     refine ⟨x,?_,hx2,?_⟩
     · rw [chunksToNats, List.getElem?_append_right (by rw [chunkNatsAux_length]; omega)]
       rw [chunkNatsAux_length]; exact hx1
     · unfold fields
       rw [List.flatMap_cons]
       have hlen : ((List.range c.count).map fun j=>BitVec.ofNat 8 (c.value >>> (8 * j))).length=c.count:=by
         simp
       rw [List.drop_append,List.drop_eq_nil_of_le (by rw [hlen]; omega),List.nil_append]
       rw [hlen,show 8 * k - c.count=8 * (k - c.count / 8) by omega]
       exact hx3
def checkZeroRow : List Nat→ Bool
 | []=>true
 | x :: xs=>(x == 0) && checkZeroRow xs
def checkRow0 : List Nat→ Bool
 | x :: xs=>(x == 1) && checkZeroRow xs
 | []=>false
def checkStepWarm (rem : Nat) (acc : Nat) : List Nat→ List Nat→ List Nat→ Bool
 | [],[],_=>true
 | p :: ps,c :: cs,orig =>
   match rem with
   | 0 =>
     match orig with
     | d :: ds =>
       let acc' := acc + p - d
       (c == acc') && checkStepWarm 0 acc' ps cs ds
     | []=>false
   | r + 1 =>
     let acc' := acc + p
     (c == acc') && checkStepWarm r acc' ps cs orig
 | _,_,_=>false
def splitRows (stride : Nat) : Nat→ List Nat→ List (List Nat) × List Nat
 | 0,ws=>([],ws)
 | n + 1,ws =>
   let (row,rest):=ws.splitAt stride
   let (rows,tail):=splitRows stride n rest
   (row :: rows,tail)
def checkCountsRows (w : Nat) : List (List Nat)→ Bool
 | []=>false
 | r0 :: rs=>checkRow0 r0 && go r0 rs
where
 go (prev : List Nat) : List (List Nat)→ Bool
  | []=>true
  | cur :: rest=>checkStepWarm w 0 prev cur prev && go cur rest
def checkCumul (target : Nat) (rowA rowBRev : List Nat) (cum : List Nat) : Bool :=
 match cum with
 | lo0 :: hi0 :: rest=>(lo0 == 0) && (hi0 == 0) && go 0 rowA rowBRev rest
 | _=>false
where
 go (acc : Nat) : List Nat→ List Nat→ List Nat→ Bool
  | [],[],[]=>acc == target
  | a :: as,b :: bs,lo :: hi :: rest =>
    let acc' := acc + a * b
    (lo == acc' % 0x10000000000000000) && (hi == acc' / 0x10000000000000000) && go acc' as bs rest
  | _,_,_=>false
def checkLayerSlice (w a b sum target : Nat) (chunkDrop wordDrop : Nat) (nChunks : Nat) : Bool :=
 let ws:=(chunksToNats ((verifyImageData.drop chunkDrop).take nChunks)).drop wordDrop
 let (rows,rest1):=splitRows (sum + 1) (a + 1) ws
 let (cum,_):=rest1.splitAt (2 * (sum + 2))
 match rows[a]?,rows[b]? with
 | some rowA,some rowB =>
   checkCountsRows w rows && checkCumul target rowA rowB.reverse cum
 | _,_=>false
theorem verifyImageData_chunk_counts :
  verifyImageData.length=533 ∧
  ((verifyImageData.take 532).all (fun c=>c.count == 512))=true ∧
  (verifyImageData[532]?.map Chunk.count)=some 376 :=
 ⟨rfl,rfl,rfl⟩
theorem verifyImage_data_eq : verifyImage.data=fields 8 verifyImageData:=rfl
theorem check_layer0_tables : checkLayerSlice 55 11 10 437 (nRanks 0) 153 0 96=true:=rfl
theorem check_layer1_tables : checkLayerSlice 44 11 11 392 (nRanks 1) 249 0 86=true:=rfl
theorem check_layer2_tables : checkLayerSlice 55 11 10 440 (nRanks 2) 335 0 97=true:=rfl
theorem check_layer3_tables : checkLayerSlice 44 11 11 396 (nRanks 3) 432 0 88=true:=rfl
attribute [local irreducible] verifyImage verifyImageData
def dpVal (w sum : Nat) : Nat→ Nat→ Nat
 | 0,j=>if j=0 then 1 else 0
 | k + 1,j=>((List.range (min (j + 1) w)).map fun d=>dpVal w sum k (j - d)).sum
private theorem count_tables_eq_dpVal (w sum : Nat) :
   ∀ a k j,k ≤ a→ j ≤ sum→ count (tables w sum a) k j=dpVal w sum k j:=by
 intro a
 induction a with
 | zero =>
   intro k j hk hj
   have hk0 : k=0:=by omega
   subst hk0
   cases j with
   | zero=>rfl
   | succ j=>simp [count,tables,dpVal]
 | succ a ih =>
   intro k j hk hj
   have hlen : (tables w sum a).size=a + 1:=by
     clear hk hj k j ih
     induction a with
     | zero=>rfl
     | succ n ihn=>simp [tables,ihn]
   by_cases hka : k ≤ a
   · have hlt : k < (tables w sum a).size := by omega
     unfold count tables
     dsimp only
     rw [Array.getElem?_push_lt hlt]
     have hih:=ih k j hka hj
     unfold count at hih
     rw [Array.getElem?_eq_getElem hlt] at hih
     exact hih
   · have hkeq : k = a + 1 := by omega
     subst hkeq
     unfold count tables
     dsimp only
     rw [← hlen,Array.getElem?_push_size,hlen]
     simp only [Option.getD_some,List.getElem?_toArray,List.getElem?_map,
       List.getElem?_range (by omega : j < sum + 1),Option.map_some,dpVal]
     congr 1
     apply List.map_congr_left
     intro d hd
     rw [List.mem_range] at hd
     exact ih a (j - d) (Nat.le_refl a) (by omega)
private theorem window_sum_step (f : Nat→ Nat) (w j : Nat) (_hw : 0 < w) :
   ((List.range (min (j + 2) w)).map fun d=>f (j + 1 - d)).sum +
     (if j + 1 ≥ w then f (j + 1 - w) else 0) =
   ((List.range (min (j + 1) w)).map fun d=>f (j - d)).sum + f (j + 1):=by
 by_cases hlt : j + 1 < w
 · have h1 : min (j + 2) w = (j + 1) + 1 := by omega
   have h2 : min (j + 1) w=j + 1:=by omega
   rw [if_neg (by omega),Nat.add_zero,h1,h2]
   rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,Nat.sub_zero]
   have hmap : List.map ((fun d=>f (j + 1 - d)) ∘ Nat.succ) (List.range (j + 1)) =
       List.map (fun d=>f (j - d)) (List.range (j + 1)):=by
     apply List.map_congr_left; intro d _; simp
   rw [hmap,Nat.add_comm]
 · have h1 : min (j + 2) w = w := by omega
   have h2 : min (j + 1) w=w:=by omega
   rw [if_pos (by omega),h1,h2]
   have hsplit1 : ((List.range (w + 1)).map fun d=>f (j + 1 - d)).sum =
       ((List.range w).map fun d=>f (j + 1 - d)).sum + f (j + 1 - w):=by
     rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
   have hsplit2 : ((List.range (w + 1)).map fun d=>f (j + 1 - d)).sum =
       f (j + 1) + ((List.range w).map fun d=>f (j - d)).sum:=by
     rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,Nat.sub_zero]
     have hmap : List.map ((fun d=>f (j + 1 - d)) ∘ Nat.succ) (List.range w) =
         List.map (fun d=>f (j - d)) (List.range w):=by
       apply List.map_congr_left; intro d _; simp
     rw [hmap]
   omega
private theorem checkZeroRow_sound (xs : List Nat) (h : checkZeroRow xs=true) :
  ∀ j < xs.length,xs[j]! = 0:=by
 induction xs with
 | nil=>intro j hj; simp at hj
 | cons x xs ih =>
  simp only [checkZeroRow,Bool.and_eq_true,beq_iff_eq] at h
  intro j hj
  cases j with
  | zero=>exact h.1
  | succ j=>exact ih h.2 j (by simpa using hj)
private theorem checkRow0_sound (xs : List Nat) (h : checkRow0 xs=true) :
  ∀ j < xs.length,xs[j]! = if j=0 then 1 else 0:=by
 cases xs with
 | nil=>simp [checkRow0] at h
 | cons x xs =>
  simp only [checkRow0,Bool.and_eq_true,beq_iff_eq] at h
  intro j hj
  cases j with
  | zero=>simp [h.1]
  | succ j =>
   simp only [Nat.succ_ne_zero,↓reduceIte]
   exact checkZeroRow_sound xs h.2 j (by simpa using hj)
private theorem checkStepWarm_sound (f : Nat→ Nat) (w : Nat) (hw : 0 < w)
   (ps cs orig : List Nat) (j0 rem acc : Nat)
   (hrem : rem=if j0 < w then w - j0 else 0)
   (hacc : acc=if j0=0 then 0 else ((List.range (min j0 w)).map fun d=>f (j0 - 1 - d)).sum)
   (hps : ∀ i < ps.length,ps[i]! = f (j0 + i))
   (horig : j0 ≥ w→ ∀ i < ps.length,orig[i]? = some (f (j0 - w + i)))
   (horig_lt : j0 < w→ ∀ i < orig.length,orig[i]! = f i)
   (horig_len : j0 < w→ ps.length + j0 ≤ orig.length)
   (hchk : checkStepWarm rem acc ps cs orig=true) :
   ps.length=cs.length ∧
   ∀ i < cs.length,cs[i]! = ((List.range (min (j0 + i + 1) w)).map fun d=>f (j0 + i - d)).sum:=by
 induction ps generalizing cs orig j0 rem acc with
 | nil =>
   cases cs with
   | nil=>exact ⟨rfl,fun i hi=>by simp at hi⟩
   | cons _ _=>simp [checkStepWarm] at hchk
 | cons p ps ih =>
   cases cs with
   | nil=>simp [checkStepWarm] at hchk
   | cons c cs =>
     have hp0 : p=f j0:=by simpa using hps 0 (by simp)
     have hps' : ∀ i < ps.length, ps[i]! = f (j0 + 1 + i) := by
       intro i hi
       have:=hps (i + 1) (by simp; omega)
       simpa [Nat.add_assoc,Nat.add_comm 1 i] using this
     cases rem with
     | zero =>
       have hjw : j0 ≥ w:=by split at hrem <;> omega
       cases orig with
       | nil=>simp [checkStepWarm] at hchk
       | cons d ds =>
         simp only [checkStepWarm,Bool.and_eq_true,beq_iff_eq] at hchk
         have hd0 : d=f (j0 - w):=by
           have:=horig hjw 0 (by simp)
           simpa using this
         have hstep : ((List.range (min (j0 + 1) w)).map fun d=>f (j0 - d)).sum =
             acc + p - d:=by
           have hjpos : j0 ≠ 0:=by omega
           rw [hacc,if_neg hjpos,hp0,hd0]
           have hws:=window_sum_step f w (j0 - 1) hw
           rw [show j0 - 1 + 1 = j0 by omega, show j0 - 1 + 2 = j0 + 1 by omega,
               if_pos (by omega)] at hws
           omega
         have hc0 : c=((List.range (min (j0 + 1) w)).map fun d=>f (j0 - d)).sum:=by
           rw [hchk.1,hstep]
         have horig' : j0 + 1 ≥ w → ∀ i < ps.length, ds[i]? = some (f (j0 + 1 - w + i)) := by
           intro _ i hi
           have:=horig hjw (i + 1) (by simp; omega)
           simpa [show j0 - w + (i + 1)=j0 + 1 - w + i by omega] using this
         obtain ⟨hlen,htail⟩:=ih cs ds (j0 + 1) 0 (acc + p - d)
           (by rw [if_neg (by omega)])
           (by rw [if_neg (by omega),show j0 + 1 - 1=j0 by omega,hstep])
           hps' horig' (fun h => by omega) (fun h => by omega) hchk.2
         refine ⟨by simp [hlen],?_⟩
         intro i hi
         cases i with
         | zero=>simpa using hc0
         | succ i =>
           have:=htail i (by simpa using hi)
           simpa [Nat.add_assoc,Nat.add_comm 1 i] using this
     | succ r =>
       have hjlt : j0 < w:=by split at hrem <;> omega
       have hr_eq : r=w - j0 - 1:=by rw [if_pos hjlt] at hrem; omega
       simp only [checkStepWarm,Bool.and_eq_true,beq_iff_eq] at hchk
       have hstep : ((List.range (min (j0 + 1) w)).map fun d=>f (j0 - d)).sum=acc + p:=by
         cases j0 with
         | zero =>
           rw [hacc,if_pos rfl,Nat.zero_add,hp0,show min 1 w=1 by omega]
           simp
         | succ j0' =>
           rw [hacc,if_neg (by omega),hp0]
           have hws := window_sum_step f w j0' hw
           rw [if_neg (by omega),Nat.add_zero] at hws
           simpa [Nat.add_comm, show 1 + (j0' + 1) = j0' + 2 by omega] using hws
       have hc0 : c=((List.range (min (j0 + 1) w)).map fun d=>f (j0 - d)).sum:=by
         rw [hchk.1,hstep]
       have horig' : j0 + 1 ≥ w → ∀ i < ps.length, orig[i]? = some (f (j0 + 1 - w + i)) := by
         intro hge i hi
         have hlen_o:=horig_len hjlt
         have hlt_o : i < orig.length:=by simp at hlen_o; omega
         rw [List.getElem?_eq_getElem hlt_o]
         have hval:=horig_lt hjlt i hlt_o
         have hget : orig[i]! = orig[i]:=by simp [hlt_o]
         rw [← hget,hval,show j0 + 1 - w + i=i by omega]
       have horig_len' : j0 + 1 < w → ps.length + (j0 + 1) ≤ orig.length := by
         intro _; have:=horig_len hjlt; simp at this; omega
       obtain ⟨hlen,htail⟩:=ih cs orig (j0 + 1) r (acc + p)
         (by split <;> omega)
         (by rw [if_neg (by omega),show j0 + 1 - 1=j0 by omega,hstep])
         hps' horig' (fun _ => horig_lt hjlt) horig_len' hchk.2
       refine ⟨by simp [hlen],?_⟩
       intro i hi
       cases i with
       | zero=>simpa using hc0
       | succ i =>
         have:=htail i (by simpa using hi)
         simpa [Nat.add_assoc,Nat.add_comm 1 i] using this
private theorem checkCountsRows_go_sound (w sum : Nat) (hw : 0 < w) (k0 : Nat)
  (prev : List Nat) (rs : List (List Nat))
  (hprev_len : prev.length=sum + 1)
  (hprev : ∀ j ≤ sum,prev[j]! = dpVal w sum k0 j)
  (hgo : checkCountsRows.go w prev rs=true) :
  ∀ m < rs.length,(rs[m]!).length=sum + 1 ∧ ∀ j ≤ sum,(rs[m]!)[j]! = dpVal w sum (k0 + 1 + m) j:=by
 induction rs generalizing k0 prev with
 | nil=>intro m hm; simp at hm
 | cons cur rest ih =>
  simp only [checkCountsRows.go,Bool.and_eq_true] at hgo
  obtain ⟨hlen,hcur⟩:=checkStepWarm_sound (dpVal w sum k0) w hw prev cur prev 0 w 0
   (by rw [if_pos hw]; omega) (by rw [if_pos rfl])
   (fun i hi=>by simpa using hprev i (by omega))
   (fun h=>by omega)
   (fun _ i hi=>hprev i (by omega))
   (fun _=>by omega)
   hgo.1
  have hcur_len : cur.length=sum + 1:=by omega
  have hcur_eq : ∀ j ≤ sum,cur[j]! = dpVal w sum (k0 + 1) j:=by
   intro j hj
   have:=hcur j (by omega)
   simpa [dpVal] using this
  intro m hm
  cases m with
  | zero=>exact ⟨hcur_len,hcur_eq⟩
  | succ m =>
   have:=ih (k0 + 1) cur hcur_len hcur_eq hgo.2 m (by simpa using hm)
   refine ⟨this.1,fun j hj => ?_⟩
   have h2:=this.2 j hj
   rw [show k0 + 1 + 1 + m=k0 + 1 + (m + 1) by omega] at h2
   exact h2
def cumSpecAux (w a b sum : Nat) : Nat→ Nat
 | 0=>0
 | j + 1=>cumSpecAux w a b sum j + dpVal w sum a j * dpVal w sum b (sum - j)
private theorem checkCumul_go_sound (w a b sum target : Nat)
  (as bs cum : List Nat) (j0 acc : Nat)
  (hacc : acc=cumSpecAux w a b sum j0)
  (has : ∀ i < as.length,as[i]! = dpVal w sum a (j0 + i))
  (hbs : ∀ i < bs.length,bs[i]! = dpVal w sum b (sum - (j0 + i)))
  (hlen_ab : as.length=bs.length)
  (hgo : checkCumul.go target acc as bs cum=true) :
  cum.length=2 * as.length ∧
  cumSpecAux w a b sum (j0 + as.length)=target ∧
  ∀ i < as.length,
   cum[2 * i]! + 2 ^ 64 * cum[2 * i + 1]! = cumSpecAux w a b sum (j0 + i + 1):=by
 induction as generalizing bs cum j0 acc with
 | nil =>
  cases bs with
  | cons _ _=>simp at hlen_ab
  | nil =>
   cases cum with
   | nil =>
    simp only [checkCumul.go,beq_iff_eq] at hgo
    exact ⟨rfl,by simpa [hacc] using hgo,fun i hi=>by simp at hi⟩
   | cons _ _=>simp [checkCumul.go] at hgo
 | cons x xs ih =>
  cases bs with
  | nil=>simp at hlen_ab
  | cons y ys =>
   cases cum with
   | nil=>simp [checkCumul.go] at hgo
   | cons lo rest1 =>
    cases rest1 with
    | nil=>simp [checkCumul.go] at hgo
    | cons hi rest =>
     simp only [checkCumul.go,Bool.and_eq_true,beq_iff_eq] at hgo
     have hx0 : x=dpVal w sum a j0:=by simpa using has 0 (by simp)
     have hy0 : y=dpVal w sum b (sum - j0):=by simpa using hbs 0 (by simp)
     have hacc' : acc + x * y = cumSpecAux w a b sum (j0 + 1) := by
      rw [hacc,hx0,hy0,cumSpecAux]
     have hpair : lo + 2 ^ 64 * hi=cumSpecAux w a b sum (j0 + 1):=by
      rw [hgo.1.1,hgo.1.2,← hacc']
      have:=Nat.mod_add_div (acc + x * y) (2 ^ 64)
      have hpow : (0x10000000000000000 : Nat)=2 ^ 64:=by decide
      rw [hpow]; omega
     obtain ⟨hclen,htot,hrest⟩:=ih ys rest (j0 + 1) (acc + x * y) hacc'
      (fun i hi=>by simpa [Nat.add_assoc,Nat.add_comm 1 i] using has (i + 1) (by simp; omega))
      (fun i hi=>by simpa [Nat.add_assoc,Nat.add_comm 1 i] using hbs (i + 1) (by simp; omega))
      (by simpa using hlen_ab) hgo.2
     refine ⟨by simp [hclen]; omega,by simpa [Nat.add_assoc,Nat.add_comm 1 xs.length] using htot,?_⟩
     intro i hi
     cases i with
     | zero=>simpa using hpair
     | succ i =>
      have:=hrest i (by simpa using hi)
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm 1 i] using this
private theorem splitRows_spec (stride n : Nat) (ws : List Nat) (h : n * stride ≤ ws.length) :
   (splitRows stride n ws).1.length=n ∧
   (∀ k < n,((splitRows stride n ws).1[k]!).length=stride ∧
     ∀ j < stride,((splitRows stride n ws).1[k]!)[j]! = ws[k * stride + j]!) ∧
   (splitRows stride n ws).2=ws.drop (n * stride):=by
 induction n generalizing ws with
 | zero =>
   simp [splitRows]
 | succ n ih =>
   rw [Nat.add_mul,Nat.one_mul] at h
   have htake_len : (ws.take stride).length=stride:=by
     rw [List.length_take]; omega
   have hdrop_len : n * stride ≤ (ws.drop stride).length:=by
     rw [List.length_drop]; omega
   obtain ⟨hrlen,hrows,hrest⟩:=ih (ws.drop stride) hdrop_len
   simp only [splitRows,List.splitAt_eq]
   refine ⟨by simp [hrlen],?_,?_⟩
   · intro k hk
     cases k with
     | zero =>
       refine ⟨htake_len,fun j hj => ?_⟩
       simp [List.getElem!_eq_getElem?_getD,List.getElem?_take_of_lt hj]
     | succ k =>
       obtain ⟨hlk,hgetk⟩:=hrows k (by omega)
       refine ⟨by simpa using hlk,fun j hj => ?_⟩
       have h1:=hgetk j hj
       have hidx : stride + (k * stride + j)=(k + 1) * stride + j:=by
         rw [Nat.add_mul,Nat.one_mul]; omega
       simpa [List.getElem!_eq_getElem?_getD,List.getElem?_drop,hidx] using h1
   · rw [hrest,List.drop_drop,show stride + n * stride=(n + 1) * stride by
       rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]]
def countsWordBase : Layer→ Nat
 | 0=>9792 | 1=>15936 | 2=>21440 | 3=>27648
def cumulWordBase : Layer→ Nat
 | 0=>15048 | 1=>20652 | 2=>26732 | 3=>32412
def cumSpec (l : Layer) (j : Nat) : Nat :=
 cumSpecAux (alphabet l) ((lengthAt l + 1) / 2) (lengthAt l / 2) (sumAt l) j
private theorem verifyImageData_chunk_mod8 (c : Chunk) (hc : c ∈ verifyImageData) :
   c.count % 8=0:=by
 obtain ⟨hlen,hall,hlast⟩:=verifyImageData_chunk_counts
 obtain ⟨idx,hidx,rfl⟩:=List.getElem_of_mem hc
 by_cases hlt : idx < 532
 · have hmem : verifyImageData[idx] ∈ verifyImageData.take 532:=by
     rw [List.mem_iff_getElem]
     exact ⟨idx,by simp [hlen]; omega,by simp⟩
   have h512:=(List.all_eq_true.mp hall) _ hmem
   simp only [beq_iff_eq] at h512
   omega
 · have heq : idx = 532 := by omega
   subst heq
   have h376 : verifyImageData[532]?.map Chunk.count=some verifyImageData[532].count:=by
     simp [List.getElem?_eq_getElem hidx]
   rw [h376] at hlast
   have hval:=Option.some.inj hlast
   omega
private theorem verifyImageData_prefix_bytes (cd : Nat) (hcd : cd ≤ 532) :
   (fields 8 (verifyImageData.take cd)).length=512 * cd:=by
 obtain ⟨hlen,hall,_⟩:=verifyImageData_chunk_counts
 rw [fields_length]
 have hmap : (verifyImageData.take cd).map Chunk.count=List.replicate cd 512:=by
   apply List.ext_getElem
   · simp [hlen]; omega
   · intro i hi1 hi2
     rw [List.length_replicate] at hi2
     simp only [List.getElem_map,List.getElem_take,List.getElem_replicate]
     have hi397 : i < verifyImageData.length:=by omega
     have hmem : verifyImageData[i]'hi397 ∈ verifyImageData.take 532:=by
       rw [List.mem_iff_getElem]
       exact ⟨i,by simp [hlen]; omega,by simp⟩
     exact beq_iff_eq.mp ((List.all_eq_true.mp hall) _ hmem)
 rw [hmap,List.sum_replicate,smul_eq_mul,Nat.mul_comm]
private theorem fields_length_eq_eight_chunks (xs : List Chunk) (h8 : ∀ c ∈ xs,c.count % 8=0) :
  (fields 8 xs).length=8 * (chunksToNats xs).length:=by
 rw [fields_length,chunksToNats_length]
 induction xs with
 | nil=>rfl
 | cons c cs ih =>
  have hc8:=h8 c (List.mem_cons_self ..)
  have hcs8 := fun c' hc' => h8 c' (List.mem_cons_of_mem c hc')
  simp only [List.map_cons,List.sum_cons,ih hcs8,Nat.mul_add]
  omega
private theorem verifyImageData_slice_word (cd wd nc : Nat)
  (hcd : cd ≤ 532) (_hsub : cd + nc ≤ 533)
  (off : Nat) (hoff : wd + off < (chunksToNats ((verifyImageData.drop cd).take nc)).length) :
  ∃ x,((chunksToNats ((verifyImageData.drop cd).take nc)).drop wd)[off]? = some x∧x < 2 ^ 64 ∧
   bytesToWordLE ((verifyImage.data.drop (8 * (64 * cd + wd + off))).take 8)=BitVec.ofNat 64 x:=by
 set sl:=(verifyImageData.drop cd).take nc
 have hsl8 : ∀ c ∈ sl,c.count % 8=0:=fun c hc =>
  verifyImageData_chunk_mod8 c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
 obtain ⟨x,hx1,hx2,hx3⟩:=fields_chunk_word sl hsl8 (wd + off) hoff
 refine ⟨x,by rw [List.getElem?_drop]; exact hx1,hx2,?_⟩
 have hdecomp : verifyImageData =
   verifyImageData.take cd ++ sl ++ verifyImageData.drop (cd + nc):=by
  rw [List.append_assoc]
  have h1 : sl ++ verifyImageData.drop (cd + nc)=verifyImageData.drop cd:=by
   dsimp only [sl]
   rw [← List.drop_drop,List.take_append_drop]
  rw [h1,List.take_append_drop]
 rw [verifyImage_data_eq,hdecomp]
 unfold fields
 rw [List.flatMap_append,List.flatMap_append]
 have hpre_len : (fields 8 (verifyImageData.take cd)).length=512 * cd :=
  verifyImageData_prefix_bytes cd hcd
 have hpre_eq : (List.flatMap (fun part=>(List.range part.count).map
   fun j=>BitVec.ofNat 8 (part.value >>> (8 * j))) (verifyImageData.take cd)).length=512 * cd :=
  hpre_len
 rw [List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by rw [hpre_eq]; omega),List.nil_append]
 rw [hpre_eq,show 8 * (64 * cd + wd + off) - 512 * cd=8 * (wd + off) by omega]
 have hsl_len' : (List.flatMap (fun part => (List.range part.count).map
   fun j=>BitVec.ofNat 8 (part.value >>> (8 * j))) sl).length=8 * (chunksToNats sl).length :=
  fields_length_eq_eight_chunks sl hsl8
 rw [List.drop_append_of_le_length (by rw [hsl_len']; omega)]
 rw [List.take_append_of_le_length (by rw [List.length_drop,hsl_len']; omega)]
 exact hx3
private theorem slice_chunks_length (cd nc : Nat) (hcd : cd ≤ 532) (hsub : cd + nc ≤ 533) :
   (chunksToNats ((verifyImageData.drop cd).take nc)).length =
     if cd + nc ≤ 532 then 64 * nc else 64 * (nc - 1) + 47:=by
 obtain ⟨hlen,hall,hlast⟩:=verifyImageData_chunk_counts
 rw [chunksToNats_length]
 have hlen_sl : ((verifyImageData.drop cd).take nc).length=nc:=by
   rw [List.length_take,List.length_drop,hlen]; omega
 by_cases hle : cd + nc ≤ 532
 · rw [if_pos hle]
   have hmap : ((verifyImageData.drop cd).take nc).map (fun c=>c.count / 8)=List.replicate nc 64:=by
     apply List.ext_getElem
     · simp [hlen]; omega
     · intro i hi1 hi2
       rw [List.length_replicate] at hi2
       simp only [List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_replicate]
       have hi397 : cd + i < verifyImageData.length:=by omega
       have hmem : verifyImageData[cd + i]'hi397 ∈ verifyImageData.take 532:=by
         rw [List.mem_iff_getElem]
         exact ⟨cd + i,by simp [hlen]; omega,by simp⟩
       have h512:=beq_iff_eq.mp ((List.all_eq_true.mp hall) _ hmem)
       omega
   rw [hmap,List.sum_replicate,smul_eq_mul,Nat.mul_comm]
 · rw [if_neg hle]
   have hnc_pos : 0 < nc:=by omega
   have hlast_idx : cd + (nc - 1)=532:=by omega
   have hsplit : (verifyImageData.drop cd).take nc =
       (verifyImageData.drop cd).take (nc - 1) ++ [verifyImageData[532]'(by omega)]:=by
     apply List.ext_getElem
     · simp [hlen_sl,hlen]; omega
     · intro i hi1 hi2
       by_cases hlt : i < nc - 1
       · rw [List.getElem_append_left (by simp [hlen]; omega)]
         simp [List.getElem_take,List.getElem_drop]
       · have hieq : i = nc - 1 := by simp [hlen_sl] at hi1; omega
         rw [List.getElem_append_right (by simp [hlen]; omega)]
         simp [List.getElem_take,List.getElem_drop,hieq,hlast_idx,hlen]
   rw [hsplit,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
   have hpre : ((verifyImageData.drop cd).take (nc - 1)).map (fun c=>c.count / 8) =
       List.replicate (nc - 1) 64:=by
     apply List.ext_getElem
     · simp [hlen]; omega
     · intro i hi1 hi2
       rw [List.length_replicate] at hi2
       simp only [List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_replicate]
       have hi397 : cd + i < verifyImageData.length:=by omega
       have hmem : verifyImageData[cd + i]'hi397 ∈ verifyImageData.take 532:=by
         rw [List.mem_iff_getElem]
         exact ⟨cd + i,by simp [hlen]; omega,by simp⟩
       have h512:=beq_iff_eq.mp ((List.all_eq_true.mp hall) _ hmem)
       omega
   rw [hpre,List.sum_replicate,smul_eq_mul,Nat.mul_comm]
   have h376 : verifyImageData[532]?.map Chunk.count = some (verifyImageData[532]'(by omega)).count := by
     simp [List.getElem?_eq_getElem (by omega : 532 < verifyImageData.length)]
   rw [h376] at hlast
   have hv:=Option.some.inj hlast
   omega
private theorem layer_slice_sound (w a b sum target cd wd nc : Nat)
   (hw : 0 < w) (hba : b ≤ a) (hcd : cd ≤ 532) (hsub : cd + nc ≤ 533)
   (hsize : wd + (a + 1) * (sum + 1) + 2 * (sum + 2) ≤
     (chunksToNats ((verifyImageData.drop cd).take nc)).length)
   (hchk : checkLayerSlice w a b sum target cd wd nc=true) :
   (∀ k j,k ≤ a→ j ≤ sum→
     bytesToWordLE ((verifyImage.data.drop (8 * (64 * cd + wd + k * (sum + 1) + j))).take 8) =
       BitVec.ofNat 64 (count (tables w sum a) k j) ∧
     count (tables w sum a) k j < 2 ^ 64) ∧
   (∀ j,j ≤ sum + 1→
     (bytesToWordLE ((verifyImage.data.drop (8 * (64 * cd + wd + (a + 1) * (sum + 1) + 2 * j))).take 8)).toNat +
     2 ^ 64 * (bytesToWordLE ((verifyImage.data.drop (8 * (64 * cd + wd + (a + 1) * (sum + 1) + 2 * j + 1))).take 8)).toNat =
       cumSpecAux w a b sum j) ∧
   cumSpecAux w a b sum (sum + 1)=target:=by
 set raw:=chunksToNats ((verifyImageData.drop cd).take nc)
 set ws:=raw.drop wd
 have hws_len : (a + 1) * (sum + 1) + 2 * (sum + 2) ≤ ws.length:=by
   simp only [ws,List.length_drop]; omega
 set sp:=splitRows (sum + 1) (a + 1) ws
 have hspec:=splitRows_spec (sum + 1) (a + 1) ws (by omega)
 change sp.1.length=a + 1 ∧
   (∀ k < a + 1,(sp.1[k]!).length=sum + 1 ∧ ∀ j < sum + 1,(sp.1[k]!)[j]! = ws[k * (sum + 1) + j]!) ∧
   sp.2=ws.drop ((a + 1) * (sum + 1)) at hspec
 obtain ⟨hrows_len,hrows,hrest⟩:=hspec
 have ha_lt : a < sp.1.length:=by omega
 have hb_lt : b < sp.1.length:=by omega
 unfold checkLayerSlice at hchk
 dsimp only at hchk
 change (match sp.1[a]?, sp.1[b]? with
   | some rowA,some rowB =>
       checkCountsRows w sp.1 && checkCumul target rowA rowB.reverse (sp.2.splitAt (2 * (sum + 2))).1
   | _,_=>false)=true at hchk
 rw [List.getElem?_eq_getElem ha_lt,List.getElem?_eq_getElem hb_lt] at hchk
 simp only [Bool.and_eq_true] at hchk
 obtain ⟨hcounts_chk,hcum_chk⟩:=hchk
 cases hsp1 : sp.1 with
 | nil=>rw [hsp1] at hrows_len; simp at hrows_len
 | cons r0 rs =>
   rw [hsp1] at hcounts_chk hrows_len
   simp only [checkCountsRows,Bool.and_eq_true] at hcounts_chk
   have hr0_info:=hrows 0 (by omega)
   rw [hsp1] at hr0_info
   have hr0_len : r0.length=sum + 1:=by simpa using hr0_info.1
   have hr0_dp : ∀ j ≤ sum,r0[j]! = dpVal w sum 0 j:=by
     intro j hj
     exact checkRow0_sound r0 hcounts_chk.1 j (by omega)
   have hgo_dp:=checkCountsRows_go_sound w sum hw 0 r0 rs hr0_len hr0_dp hcounts_chk.2
   have hall_dp : ∀ k ≤ a,∀ j ≤ sum,ws[k * (sum + 1) + j]! = dpVal w sum k j:=by
     intro k hk j hj
     have hget:=(hrows k (by omega)).2 j (by omega)
     rw [← hget,hsp1]
     cases k with
     | zero=>simpa using hr0_dp j hj
     | succ k' =>
       have hk'_lt : k' < rs.length := by simp at hrows_len; omega
       have := (hgo_dp k' hk'_lt).2 j hj
       simpa [Nat.add_comm 1 k'] using this
   have hcounts_out : ∀ k j,k ≤ a→ j ≤ sum→
       bytesToWordLE ((verifyImage.data.drop (8 * (64 * cd + wd + k * (sum + 1) + j))).take 8) =
         BitVec.ofNat 64 (count (tables w sum a) k j) ∧
       count (tables w sum a) k j < 2 ^ 64:=by
     intro k j hk hj
     have hoff : wd + (k * (sum + 1) + j) < raw.length:=by
       have hmul : k * (sum + 1) + j < (a + 1) * (sum + 1):=by
         have : k * (sum + 1) + (sum + 1) ≤ (a + 1) * (sum + 1):=by
           rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
         omega
       omega
     obtain ⟨x,hx1,hx2,hx3⟩:=verifyImageData_slice_word cd wd nc hcd hsub (k * (sum + 1) + j) hoff
     have hx_ws : ws[k * (sum + 1) + j]! = x:=by
       rw [List.getElem!_eq_getElem?_getD,show ws[k * (sum + 1) + j]? = some x from hx1]; rfl
     have hdp:=hall_dp k hk j hj
     have hct:=count_tables_eq_dpVal w sum a k j hk hj
     rw [hct,← hdp,hx_ws]
     refine ⟨?_,hx2⟩
     simpa [Nat.add_assoc] using hx3
   set cum:=(sp.2.splitAt (2 * (sum + 2))).1
   have hcum_len : cum.length=2 * (sum + 2):=by
     simp only [cum,List.splitAt_eq,List.length_take,hrest,List.length_drop]; omega
   have hcum_get : ∀ t < 2 * (sum + 2),cum[t]! = ws[(a + 1) * (sum + 1) + t]! := by
     intro t ht
     simp only [cum,List.splitAt_eq,List.getElem!_eq_getElem?_getD,List.getElem?_take_of_lt ht,
       hrest,List.getElem?_drop]
   have hrowA_eq : (sp.1[a]'ha_lt).length=sum + 1 ∧
       ∀ j ≤ sum,(sp.1[a]'ha_lt)[j]! = dpVal w sum a j:=by
     have hi:=hrows a (by omega)
     have hget : sp.1[a]! = sp.1[a]'ha_lt:=by simp [ha_lt]
     rw [hget] at hi
     exact ⟨hi.1,fun j hj=>by rw [hi.2 j (by omega)]; exact hall_dp a (Nat.le_refl a) j hj⟩
   have hrowB_eq : (sp.1[b]'hb_lt).length=sum + 1 ∧
       ∀ j ≤ sum,(sp.1[b]'hb_lt)[j]! = dpVal w sum b j:=by
     have hi:=hrows b (by omega)
     have hget : sp.1[b]! = sp.1[b]'hb_lt:=by simp [hb_lt]
     rw [hget] at hi
     exact ⟨hi.1,fun j hj=>by rw [hi.2 j (by omega)]; exact hall_dp b hba j hj⟩
   have hrowBRev_eq : ∀ j < (sp.1[b]'hb_lt).reverse.length,
       (sp.1[b]'hb_lt).reverse[j]! = dpVal w sum b (sum - j):=by
     intro j hj
     rw [List.length_reverse] at hj
     have hlt : j < (sp.1[b]'hb_lt).reverse.length:=by rw [List.length_reverse]; exact hj
     have hget : (sp.1[b]'hb_lt).reverse[j]! = (sp.1[b]'hb_lt).reverse[j]'hlt:=by
       rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hlt]; rfl
     rw [hget,List.getElem_reverse]
     have hidx : (sp.1[b]'hb_lt).length - 1 - j=sum - j:=by omega
     have hget2 : (sp.1[b]'hb_lt)[(sp.1[b]'hb_lt).length - 1 - j]'(by omega) =
         (sp.1[b]'hb_lt)[sum - j]! := by
       simp [hidx,show sum - j < (sp.1[b]'hb_lt).length by omega]
     rw [hget2]
     exact hrowB_eq.2 (sum - j) (by omega)
   cases hcum_cases : cum with
   | nil=>rw [hcum_cases] at hcum_len; simp at hcum_len
   | cons lo0 rest0 =>
     cases rest0 with
     | nil=>rw [hcum_cases] at hcum_len; simp at hcum_len; omega
     | cons hi0 cumRest =>
       rw [hcum_cases] at hcum_chk
       simp only [checkCumul,Bool.and_eq_true,beq_iff_eq] at hcum_chk
       obtain ⟨⟨hlo0,hhi0⟩,hgo_cum⟩:=hcum_chk
       obtain ⟨_,htot,hcum_vals⟩:=checkCumul_go_sound w a b sum target
         (sp.1[a]'ha_lt) (sp.1[b]'hb_lt).reverse cumRest 0 0 rfl
         (fun i hi=>by simpa using hrowA_eq.2 i (by omega))
         (fun i hi=>by simpa using hrowBRev_eq i hi)
         (by rw [List.length_reverse,hrowA_eq.1,hrowB_eq.1])
         hgo_cum
       refine ⟨hcounts_out,?_,by simpa [hrowA_eq.1] using htot⟩
       intro j hj
       have hoff0 : wd + ((a + 1) * (sum + 1) + 2 * j) < raw.length:=by omega
       have hoff1 : wd + ((a + 1) * (sum + 1) + 2 * j + 1) < raw.length:=by omega
       obtain ⟨x0,hx0_1,hx0_2,hx0_3⟩ :=
         verifyImageData_slice_word cd wd nc hcd hsub ((a + 1) * (sum + 1) + 2 * j) hoff0
       obtain ⟨x1,hx1_1,hx1_2,hx1_3⟩ :=
         verifyImageData_slice_word cd wd nc hcd hsub ((a + 1) * (sum + 1) + 2 * j + 1) hoff1
       have hlo_eq : (bytesToWordLE ((verifyImage.data.drop
           (8 * (64 * cd + wd + (a + 1) * (sum + 1) + 2 * j))).take 8)).toNat=x0:=by
         rw [show 64 * cd + wd + (a + 1) * (sum + 1) + 2 * j =
           64 * cd + wd + ((a + 1) * (sum + 1) + 2 * j) by omega,hx0_3,
           BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx0_2]
       have hhi_eq : (bytesToWordLE ((verifyImage.data.drop
           (8 * (64 * cd + wd + (a + 1) * (sum + 1) + 2 * j + 1))).take 8)).toNat=x1:=by
         rw [show 64 * cd + wd + (a + 1) * (sum + 1) + 2 * j + 1 =
           64 * cd + wd + ((a + 1) * (sum + 1) + 2 * j + 1) by omega,hx1_3,
           BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx1_2]
       rw [hlo_eq,hhi_eq]
       have hws0 : cum[2 * j]! = x0:=by
         rw [hcum_get (2 * j) (by omega), List.getElem!_eq_getElem?_getD,
             show ws[(a + 1) * (sum + 1) + 2 * j]? = some x0 from hx0_1]; rfl
       have hws1 : cum[2 * j + 1]! = x1:=by
         rw [hcum_get (2 * j + 1) (by omega), List.getElem!_eq_getElem?_getD,
             show ws[(a + 1) * (sum + 1) + (2 * j + 1)]? = some x1 by
               rw [show (a + 1) * (sum + 1) + (2 * j + 1)=(a + 1) * (sum + 1) + 2 * j + 1 by omega]
               exact hx1_1]; rfl
       cases j with
       | zero =>
         rw [hcum_cases] at hws0 hws1
         simp only [Nat.mul_zero,Nat.zero_add,List.getElem!_cons_zero,List.getElem!_cons_succ] at hws0 hws1
         rw [← hws0,← hws1,hlo0,hhi0]; rfl
       | succ j' =>
         have hj'_lt : j' < (sp.1[a]'ha_lt).length := by omega
         have hv := hcum_vals j' hj'_lt
         rw [hcum_cases] at hws0 hws1
         have h0' : cumRest[2 * j']! = x0 := by
           simpa [Nat.mul_add,Nat.add_assoc] using hws0
         have h1' : cumRest[2 * j' + 1]! = x1 := by
           simpa [Nat.mul_add,Nat.add_assoc] using hws1
         rw [← h0',← h1']
         simpa using hv
theorem verifyImage_tables_all (l : Layer) :
   (∀ k j,k ≤ (lengthAt l + 1) / 2→ j ≤ sumAt l→
     bytesToWordLE ((verifyImage.data.drop (8 * (countsWordBase l + k * (sumAt l + 1) + j))).take 8) =
       BitVec.ofNat 64 (count (tables (alphabet l) (sumAt l) ((lengthAt l + 1) / 2)) k j) ∧
     count (tables (alphabet l) (sumAt l) ((lengthAt l + 1) / 2)) k j < 2 ^ 64) ∧
   (∀ j,j ≤ sumAt l + 1→
     (bytesToWordLE ((verifyImage.data.drop (8 * (cumulWordBase l + 2 * j))).take 8)).toNat +
     2 ^ 64 * (bytesToWordLE ((verifyImage.data.drop (8 * (cumulWordBase l + 2 * j + 1))).take 8)).toNat =
       cumSpec l j) ∧
   cumSpec l (sumAt l + 1)=nRanks l:=by
 fin_cases l
 · have hlen := slice_chunks_length 153 96 (by decide) (by decide)
   simpa [countsWordBase,cumulWordBase,cumSpec,alphabet,lengthAt,sumAt] using
     layer_slice_sound 55 11 10 437 (nRanks 0) 153 0 96 (by decide) (by decide) (by decide) (by decide)
       (by rw [hlen]; decide) check_layer0_tables
 · have hlen := slice_chunks_length 249 86 (by decide) (by decide)
   simpa [countsWordBase,cumulWordBase,cumSpec,alphabet,lengthAt,sumAt] using
     layer_slice_sound 44 11 11 392 (nRanks 1) 249 0 86 (by decide) (by decide) (by decide) (by decide)
       (by rw [hlen]; decide) check_layer1_tables
 · have hlen := slice_chunks_length 335 97 (by decide) (by decide)
   simpa [countsWordBase,cumulWordBase,cumSpec,alphabet,lengthAt,sumAt,nRanks] using
     layer_slice_sound 55 11 10 440 (nRanks 2) 335 0 97 (by decide) (by decide) (by decide) (by decide)
       (by rw [hlen]; decide) check_layer2_tables
 · have hlen := slice_chunks_length 432 88 (by decide) (by decide)
   simpa [countsWordBase,cumulWordBase,cumSpec,alphabet,lengthAt,sumAt] using
     layer_slice_sound 44 11 11 396 (nRanks 3) 432 0 88 (by decide) (by decide) (by decide) (by decide)
       (by rw [hlen]; decide) check_layer3_tables
theorem cumSpec_succ (l : Layer) (j : Nat) (hj : j ≤ sumAt l) :
  let c:=tables (alphabet l) (sumAt l) ((lengthAt l + 1) / 2)
  cumSpec l (j + 1)=cumSpec l j +
   count c ((lengthAt l + 1) / 2) j * count c (lengthAt l / 2) (sumAt l - j):=by
 dsimp only [cumSpec,cumSpecAux]
 have h1:=count_tables_eq_dpVal (alphabet l) (sumAt l) ((lengthAt l + 1) / 2) ((lengthAt l + 1) / 2) j (Nat.le_refl _) hj
 have h2:=count_tables_eq_dpVal (alphabet l) (sumAt l) ((lengthAt l + 1) / 2) (lengthAt l / 2) (sumAt l - j) (by fin_cases l <;> decide) (by omega)
 rw [h1,h2]
theorem cumSpec_zero (l : Layer) : cumSpec l 0=0:=rfl
theorem count_tables_recurrence (w sum a k j : Nat) (hk : k < a) (hj : j ≤ sum) :
  count (tables w sum a) (k + 1) j =
   ((List.range (min (j + 1) w)).map fun d=>count (tables w sum a) k (j - d)).sum:=by
 rw [count_tables_eq_dpVal w sum a (k + 1) j (by omega) hj,dpVal]
 congr 1
 apply List.map_congr_left
 intro d hd
 rw [List.mem_range] at hd
 exact (count_tables_eq_dpVal w sum a k (j - d) (by omega) (by omega)).symm
theorem count_tables_zero (w sum a j : Nat) (hj : j ≤ sum) :
  count (tables w sum a) 0 j=if j=0 then 1 else 0:=by
 exact count_tables_eq_dpVal w sum a 0 j (Nat.zero_le a) hj
end A156.VerifyHT.Tables
end
