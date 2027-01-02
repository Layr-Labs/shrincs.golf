-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Keygen
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def pairBits (u v : Word):=((v <<< (1:Nat)) &&& 2#64) ||| (u &&& 1#64)
theorem high_word (x : Node) : highNode x=word (x.toNat / 2^128):=by
 have hx:=x.isLt
 apply asWord
 rw [highNode,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
theorem pair_bits (x y : Node) : pairBits (highNode x) (highNode y)=word (A156.Flow.hi [x,y]):=by
 have hx:=x.isLt
 have hy:=y.isLt
 rw [high_word,high_word]
 simp only [A156.Flow.hi,Nat.mul_zero,Nat.add_zero]
 rcases (show x.toNat/2^128 = 0 ∨ x.toNat/2^128 = 1 by omega) with e|e <;>
   rcases (show y.toNat/2^128=0∨y.toNat/2^128=1 by omega) with f|f <;> rw [e,f] <;> decide
def mixHead (p a b : Word):=((pairBits a b <<< (40:Nat)) ||| p) + 2816#64
theorem mix_mask (site : Nat) (x y : Node) (hs : site < 2053) :
  mixHead (word (site*2^16)) (highNode x) (highNode y) =
   word (hdr 0 11 0 site 0 0 (A156.Flow.hi [x,y])):=by
 have hx:=x.isLt
 have hy:=y.isLt
 have ht : A156.Flow.hi [x,y] < 4:=by simp only [A156.Flow.hi];omega
 apply asWord
 rw [mixHead,pair_bits,BitVec.toNat_add,BitVec.toNat_or,
  BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,word_num (by omega),word_num (by omega),
  Nat.mod_eq_of_lt (by omega : A156.Flow.hi [x,y]*2^40 < 2^64),Nat.or_comm,glue 40 (by omega)]
 rw [show (2816#64).toNat=2816 by decide,hdr]
 omega
variable {s : MachineState} {d : Draw} {x y : Node}
theorem merge_header (h : DoneB s d x y) :
  (merged s).getMem (word 0xfcd3f8)=word (hdr 0 11 0 (here d) 0 0 (A156.Flow.hi [x,y])):=by
 change mixHead (s.getReg .x16) (s.getReg .x8) (s.getReg .x12)=_
 rw [h.common.site,h.common.left.hi,h.cells.hi]
 exact mix_mask (here d) x y (ringSite_lt _ _)
end A156.VerifyWalk.Terminal
end
section
namespace A156.Cached
open ShrincsGolf RiscvZkvm.Rv64 RiscvZkvm.Interpreter OracleComp OracleSpec
open A156.Paid A156.Yukon
abbrev Code:=Array (Option Riscv.Instruction)
def fetch (prog : Code) (s : MachineState) : Option Riscv.Instruction :=
 if 0x1000 ≤ s.pc.toNat∧s.pc.toNat % 4=0 then
  prog[(s.pc.toNat-0x1000)/4]?.join
 else none
abbrev Observation:=Log × Riscv.Execution
def observe (h : Hash) (x : OracleComp HashSpec Riscv.Execution)
  (l : Log) (c b : Nat) : Observation :=
 (l.reverse ++ log h x,(evalWithAnswerFn h x).charge c b)
variable (h : Hash) (l : Log) (c b : Nat)
theorem observe_exit (e : Riscv.Exit) (s : MachineState) (x : Nat) :
  observe h (pure ⟨e,s,x,0⟩) l c b=(l.reverse,⟨e,s,c+x,b⟩):=by
 simp only [observe,log_pure,List.append_nil,evalWithAnswerFn_pure,
  Riscv.Execution.charge,Nat.add_zero]
theorem observe_next (p : OracleComp HashSpec Riscv.Execution) (x : Nat) :
  observe h (p >>= fun v=>pure (v.charge x 0)) l c b =
  observe h p l (c+x) b:=by
 simp only [observe,log_bind,log_pure,List.append_nil,evalWithAnswerFn_bind,
  evalWithAnswerFn_pure,Riscv.Execution.charge,Nat.add_assoc,Nat.zero_add]
theorem observe_hash (q : Query) (k : BitVec 256→ OracleComp HashSpec Riscv.Execution) :
   observe h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= fun a =>
     k a >>= fun v=>pure (v.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks)) l c b =
   observe h (k (h q)) ((q,h q)::l)
     (c + ORACLE_QUERY_RISCV_CYCLES * q.blocks) (b+q.blocks):=by
 have step {A : Type} (u : BitVec 256→ OracleComp HashSpec A) :
     evalWithAnswerFn h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= u) =
       evalWithAnswerFn h (u (h q)):=by rw [evalWithAnswerFn_bind]; rfl
 unfold observe
 rw [step,log_query,log_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
 simp only [Riscv.Execution.charge,log_pure,List.append_nil,Nat.add_assoc,
   List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
end A156.Cached
end
section
namespace A156.KeyBytes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem extractByte_getLsbD (w : Word) (pos i : Nat) :
  (extractByte w pos).getLsbD i=(decide (i < 8) && w.getLsbD (pos * 8 + i)):=by
 unfold extractByte
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
  Nat.add_comm]
private theorem byte_sum_lt (n : Nat) (f : Nat→ BitVec 8) :
  (∑ i ∈ Finset.range n,(f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * n):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [Finset.sum_range_succ,Nat.mul_succ,pow_add]
  have hf : (f n).toNat + 1 ≤ 2 ^ 8:=(f n).isLt
  calc
   (∑ i ∈ Finset.range n,(f i).toNat * 2 ^ (8 * i)) + (f n).toNat * 2 ^ (8 * n)
    < 2 ^ (8 * n) + (f n).toNat * 2 ^ (8 * n):=Nat.add_lt_add_right ih _
   _=((f n).toNat + 1) * 2 ^ (8 * n):=by ring
   _ ≤ 2 ^ 8 * 2 ^ (8 * n):=Nat.mul_le_mul_right _ hf
   _=2 ^ (8 * n) * 2 ^ 8:=Nat.mul_comm _ _
theorem readBuffer_toNat (s : MachineState) (base n : Nat) :
  (readBuffer s base n).toNat =
   ∑ i ∈ Finset.range n,(s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i):=by
 unfold readBuffer; rw [BitVec.toNat_ofNat]
 exact Nat.mod_eq_of_lt (byte_sum_lt n _)
theorem readBuffer_extractByte (s : MachineState) (base n j : Nat) (hj : j < n) :
   (readBuffer s base n).extractLsb' (8 * j) 8 = s.getByte (BitVec.ofNat 64 (base + j)) := by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.extractLsb'_toNat,readBuffer_toNat,Nat.shiftRight_eq_div_pow]
 set f : Nat→ BitVec 8:=fun i=>s.getByte (BitVec.ofNat 64 (base + i))
 have hsplit : (∑ i ∈ Finset.range n,(f i).toNat * 2 ^ (8 * i)) =
     (∑ i ∈ Finset.range j,(f i).toNat * 2 ^ (8 * i)) +
     (f j).toNat * 2 ^ (8 * j) +
     (∑ i ∈ Finset.range (n - (j + 1)),(f (j + 1 + i)).toNat * 2 ^ (8 * (j + 1 + i))):=by
   have h1 : n=(j + 1) + (n - (j + 1)):=by omega
   conv_lhs=>rw [h1,Finset.sum_range_add,Finset.sum_range_succ]
 rw [hsplit]
 have hlo : (∑ i ∈ Finset.range j,(f i).toNat * 2 ^ (8 * i)) < 2 ^ (8 * j):=byte_sum_lt j f
 have hhi : ∃ q,(∑ i ∈ Finset.range (n - (j + 1)),(f (j + 1 + i)).toNat * 2 ^ (8 * (j + 1 + i))) =
     q * 2 ^ 8 * 2 ^ (8 * j):=by
   refine ⟨∑ i ∈ Finset.range (n - (j + 1)),(f (j + 1 + i)).toNat * 2 ^ (8 * i),?_⟩
   rw [Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl; intro i _
   rw [show 8 * (j + 1 + i)=8 * i + 8 + 8 * j by omega,pow_add,pow_add]; ring
 rcases hhi with ⟨q,hq⟩; rw [hq]
 have hcomb : (∑ i ∈ Finset.range j,(f i).toNat * 2 ^ (8 * i)) +
     (f j).toNat * 2 ^ (8 * j) + q * 2 ^ 8 * 2 ^ (8 * j) =
     (∑ i ∈ Finset.range j,(f i).toNat * 2 ^ (8 * i)) +
     ((f j).toNat + q * 2 ^ 8) * 2 ^ (8 * j):=by ring
 rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (8 * j)),
   Nat.div_eq_of_lt hlo,Nat.zero_add,Nat.add_mul_mod_self_right]
 exact Nat.mod_eq_of_lt (f j).isLt
theorem readBuffer_getLsbD (s : MachineState) (base n i : Nat) (hi : i < 8 * n) :
  (readBuffer s base n).getLsbD i =
   (s.getByte (BitVec.ofNat 64 (base + i / 8))).getLsbD (i % 8):=by
 have hbyte:=readBuffer_extractByte s base n (i / 8) (by omega)
 have hbit:=congrArg (fun b : BitVec 8=>b.getLsbD (i % 8)) hbyte
 have hlt8 : i % 8 < 8:=Nat.mod_lt i (by decide)
 have hdivmod : 8 * (i / 8) + i % 8=i:=by omega
 simpa [BitVec.getLsbD_extractLsb',hlt8,hdivmod] using hbit
theorem getByte_aligned_eq (s : MachineState) (src : Word) (hal : src.toNat % 8=0)
   (m b : Nat) (hb : b < 8) (hbound : src.toNat + 8 * m + b < 2 ^ 64) :
   s.getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) =
     extractByte (s.getMem (src + BitVec.ofNat 64 (8 * m))) b:=by
 have haddr : BitVec.ofNat 64 (src.toNat + (8 * m + b))=src + BitVec.ofNat 64 (8 * m + b):=by
   apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
 rw [haddr]; unfold MachineState.getByte
 obtain ⟨h1,h2⟩:=aligned_add src (BitVec.ofNat 64 (8 * m + b)) hal
 rw [h1,h2,byteOffset_eq]
 have hlt : (BitVec.ofNat 64 (8 * m + b)).toNat=8 * m + b:=by
   rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
 congr 2
 · congr 1; apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat,hlt,BitVec.toNat_ofNat]; omega
 · rw [hlt]; omega
theorem extractByte_bytesToWordLE (bs : List (BitVec 8)) (j : Nat) (hj : j < 8) :
   extractByte (bytesToWordLE bs) j=bs[j]?.getD 0:=by
 unfold bytesToWordLE
 have hsh_lt : ∀ (b : BitVec 8) (c : Word) (k : Nat),c.toNat < 64→ k < 64→
     ((b.zeroExtend 64) <<< c).getLsbD k =
       if c.toNat ≤ k∧k < c.toNat + 8 then b.getLsbD (k - c.toNat) else false:=by
   intro b c k hc hk
   simp only [BitVec.shiftLeft_eq',BitVec.getLsbD_shiftLeft,BitVec.truncate_eq_setWidth,
     BitVec.getLsbD_setWidth,hk,decide_true,Bool.true_and]
   by_cases h1 : c.toNat ≤ k
   · by_cases h2 : k < c.toNat + 8
     · simp [h1,h2,show ¬ (k < c.toNat) by omega,show k - c.toNat < 64 by omega]
     · simp [h1,h2,show ¬ (k < c.toNat) by omega,BitVec.getLsbD_of_ge b (k - c.toNat) (by omega)]
   · simp [h1,show k < c.toNat by omega]
 have h0 : ∀ (b : BitVec 8) (k : Nat),k < 64→
     (b.zeroExtend 64).getLsbD k=if k < 8 then b.getLsbD k else false:=by
   intro b k hk
   simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,hk,decide_true,Bool.true_and]
   by_cases h : k < 8
   · simp [h]
   · simp [h,BitVec.getLsbD_of_ge b k (by omega)]
 apply BitVec.eq_of_getLsbD_eq; intro i hi
 rw [extractByte_getLsbD]; simp only [hi,decide_true,Bool.true_and,BitVec.getLsbD_or]
 have hk : j * 8 + i < 64:=by omega
 rw [h0 _ _ hk, hsh_lt _ (8 : Word) _ (by decide) hk, hsh_lt _ (16 : Word) _ (by decide) hk,
   hsh_lt _ (24 : Word) _ (by decide) hk,hsh_lt _ (32 : Word) _ (by decide) hk,
   hsh_lt _ (40 : Word) _ (by decide) hk,hsh_lt _ (48 : Word) _ (by decide) hk,
   hsh_lt _ (56 : Word) _ (by decide) hk]
 rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
   (simp only [show (8 : Word).toNat=8 from rfl,show (16 : Word).toNat=16 from rfl,
     show (24 : Word).toNat=24 from rfl,show (32 : Word).toNat=32 from rfl,
     show (40 : Word).toNat=40 from rfl,show (48 : Word).toNat=48 from rfl,
     show (56 : Word).toNat=56 from rfl]; interval_cases i <;> simp)
theorem getMem_writeBytesAsWords_ne (s : MachineState) (base : Word) (bs : List (BitVec 8)) (a : Word)
   (h : ∀ k,8 * k < bs.length→ a ≠ base + BitVec.ofNat 64 (8 * k)) :
   (s.writeBytesAsWords base bs).getMem a=s.getMem a:=by
 induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
 | h bs ih =>
   cases bs with
   | nil=>unfold MachineState.writeBytesAsWords; rfl
   | cons b bs' =>
     rw [MachineState.writeBytesAsWords]
     have hlen : ((b :: bs').drop 8).length < (b :: bs').length:=by simp
     rw [ih _ hlen]
     · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
     · intro k hk; simp only [List.length_drop,List.length_cons] at hk
       have hne:=h (k + 1) (by simp; omega)
       intro heq; apply hne; rw [heq,BitVec.add_assoc]; congr 1
       apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
       have h8 : (8 : Word).toNat=8:=rfl; rw [h8]; omega
theorem getByte_writeBytesAsWords_eq (s : MachineState) (base : Word) (bs : List (BitVec 8))
   (hal : base.toNat % 8=0) (hbound : base.toNat + bs.length + 8 < 2 ^ 64)
   (i : Nat) (hi : i < bs.length) :
   (s.writeBytesAsWords base bs).getByte (base + BitVec.ofNat 64 i)=bs[i]:=by
 induction bs using WellFounded.induction (measure List.length).wf generalizing s base i with
 | h bs ih =>
   cases bs with
   | nil=>cases hi
   | cons b bs' =>
     rw [MachineState.writeBytesAsWords]
     by_cases hi8 : i < 8
     · have haddr : base + BitVec.ofNat 64 i=BitVec.ofNat 64 (base.toNat + (8 * 0 + i)):=by
         apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
       rw [haddr, getByte_aligned_eq _ base hal 0 i hi8 (by omega),
         show BitVec.ofNat 64 (8 * 0)=0#64 from rfl,BitVec.add_zero]
       rw [getMem_writeBytesAsWords_ne]
       · rw [MachineState.getMem_setMem_eq,extractByte_bytesToWordLE _ i hi8]
         cases i with
         | zero=>rfl
         | succ i' =>
           simp only [List.length_cons] at hi
           simp [List.getElem?_take_of_lt (by omega : i' < 7),
             List.getElem?_eq_getElem (by omega : i' < bs'.length)]
       · intro k hk; simp only [List.length_drop,List.length_cons] at hk hbound
         intro heq; have h1:=congrArg BitVec.toNat heq
         rw [BitVec.add_assoc,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
           show (8 : Word).toNat=8 from rfl,
           Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
           Nat.mod_eq_of_lt (by omega : 8 + 8 * k < 2 ^ 64),
           Nat.mod_eq_of_lt (by omega)] at h1; omega
     · simp only [List.length_cons] at hbound hi
       have hlen : ((b :: bs').drop 8).length < (b :: bs').length:=by simp
       have hbase8 : (base + 8).toNat=base.toNat + 8:=by
         rw [BitVec.toNat_add,show (8 : Word).toNat=8 from rfl]; omega
       have haddr : base + BitVec.ofNat 64 i=(base + 8) + BitVec.ofNat 64 (i - 8):=by
         rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
         rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
           show (8 : Word).toNat=8 from rfl,
           Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
           Nat.mod_eq_of_lt (by omega : i - 8 < 2 ^ 64),
           Nat.mod_eq_of_lt (by omega : 8 + (i - 8) < 2 ^ 64)]; omega
       rw [haddr, ih _ hlen _ (base + 8) (by rw [hbase8]; omega)
         (by rw [hbase8]; simp only [List.length_drop,List.length_cons]; omega) (i - 8) (by simp; omega)]
       cases i with
       | zero=>omega
       | succ i' => simp only [List.drop_succ_cons, List.getElem_drop, List.getElem_cons_succ]; congr 1; omega
theorem getByte_writeBytesAsWords_bytes {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8=0) (hbound : base.toNat + n + 8 < 2 ^ 64)
    (i : Nat) (hi : i < n) :
    (s.writeBytesAsWords base (bytes v)).getByte (base + BitVec.ofNat 64 i) =
      v.extractLsb' (8 * i) 8 := by
  have hlen : (bytes v).length=n:=by simp [bytes]
  simpa [bytes] using getByte_writeBytesAsWords_eq s base (bytes v) hal (by omega) i (by omega)
theorem getMem_of_getByte {n : Nat} (s : MachineState) (base : Word) (v : Bytes n)
    (hal : base.toNat % 8=0) (hbound : base.toNat + n < 2 ^ 64)
    (hbytes : ∀ i < n, s.getByte (base + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8)
    (k : Nat) (hk : 8 * k + 8 ≤ n) :
    s.getMem (base + BitVec.ofNat 64 (8 * k)) = v.extractLsb' (64 * k) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  set b:=j / 8; set r:=j % 8
  have hb : b < 8:=by omega
  have hr : r < 8:=Nat.mod_lt _ (by decide)
  have h1:=getByte_aligned_eq s base hal k b hb (by omega)
  have haddr : BitVec.ofNat 64 (base.toNat + (8 * k + b))=base + BitVec.ofNat 64 (8 * k + b):=by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haddr,hbytes (8 * k + b) (by omega)] at h1
  have hbit:=congrArg (fun x : BitVec 8=>x.getLsbD r) h1
  rw [extractByte_getLsbD] at hbit
  simp only [hr,decide_true,Bool.true_and,BitVec.getLsbD_extractLsb',
    show b * 8 + r=j by omega,show 8 * (8 * k + b) + r=64 * k + j by omega,hj] at hbit ⊢
  exact hbit.symm
end A156.KeyBytes
end
section
namespace A156.KeyPrefix
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def cut (pc : Word) (n : Nat) : List (BitVec 32) :=
 (keygenImage.code.drop ((pc.toNat-4096)/4)).take n
theorem at_cut (pc : Word) (n : Nat) (low : 4096 ≤ pc.toNat)
  (align : pc.toNat % 4=0) (high : pc.toNat + 4*n < 2^64) :
  CodeAt keygenImage pc (cut pc n):=by
 refine ⟨low,align,?_,List.take_prefix ..⟩
 exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _
  (List.length_take_le n _)) _) high
def sp : Word:=16777136
def beginAt : SymState:={ SymState.init with regs:=SymState.init.regs.set .x2 (.c sp) }
shrincs_block enter:=symRunAux {} (cut 4096 2) 4096 2 beginAt
shrincs_block main:=symRunAux {} (cut 6700 6) 6700 6 enter.res.st
shrincs_block retain:=symRunAux {} (cut 4112 48) 4112 48 main.res.st
shrincs_block prf0:=symRunAux {} (cut 4324 60) 4324 60 retain.res.st
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def prep : SymState:={ SymState.init with regs:=SymState.init.regs.set .x2 (.c 16775760) }
def cont : SymState:={ prep with regs:=prep.regs.set .x13 (.c 0) }
shrincs_block prf1:=symRunAux {} (cut 4564 8) 4564 8 cont
shrincs_block prf2:=symRunAux {} (cut 4596 8) 4596 8 cont
shrincs_block prf3:=symRunAux {} (cut 4628 8) 4628 8 cont
shrincs_block prf4:=symRunAux {} (cut 4660 8) 4660 8 cont
end A156.KeyPrefix
end
