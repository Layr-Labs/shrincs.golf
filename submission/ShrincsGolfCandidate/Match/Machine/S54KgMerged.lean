import ShrincsGolfCandidate.Match.Machine.KgJoin
local macro "om" : tactic => `(tactic| omega)
local macro "dc" : tactic => `(tactic| decide)
local notation "W64" => BitVec.ofNat 64
local notation "BVE" => BitVec.eq_of_toNat_eq
local notation "BVZ" => BitVec.add_zero
local notation "BVO" => BitVec.toNat_ofNat
local notation "BVA" => BitVec.toNat_add
local notation "NML" => Nat.mod_eq_of_lt
local notation "MGR" => RiscvZkvm.Rv64.MachineState.getReg_setPC
local notation "MGM" => RiscvZkvm.Rv64.MachineState.getMem_setPC
local notation "SGR" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getReg
local notation "SPC" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_pc
local notation "SGM" => ShrincsGolfCandidate.M167_2832.Machine.Rv.SymState.toState_getMem
local notation "BVN" => ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
set_option debug.skipKernelTC true
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable foldTable foldTableRow)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91 lowAt upperPair PairAt BuffersBase
 sourceAt siblings walk_query tail_payload pointerBase tabOffset payload)
open ShrincsGolfCandidate.S2769.Machine (pairA)
open ShrincsGolfCandidate.S2769.CosetNTT (P reverseIndex stage passes dit dit_eq_transform root_order)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
abbrev HT (i:Nat):Word:=S54_PC_ht_tree+W64 (4*i)
abbrev RFC (i:Nat):Word:=S54_PC_run_fold_chain+W64 (4*i)
private theorem mem_bytes_val_ht:MEMORY_BYTES=16777216:=rfl
private theorem vm_lo_val_ht:VM_LO=0xf80000:=rfl
private theorem ht_cost_add {a b:ExecCost} {K K' B B':Nat}
    (h:Cost a K B) (h':Cost b K' B'):Cost (a.add b) (K+K') (B+B'):=by
 unfold Cost ExecCost.add at *;constructor <;> simp only [Nat.mul_add] <;> om
private theorem ht_cost_mono {a:ExecCost} {K K' B B':Nat}
    (h:Cost a K B) (hK:K ≤ K') (hB:B ≤ B'):Cost a K' B' :=
 ⟨h.1.trans (by om),h.2.trans hB⟩
theorem safeSeqM_run {image:Image} {α:Type} {f:Nat -> OracleComp HashSpec α}
    {I:Nat -> List α -> MachineState -> Prop} {n m K B:Nat}
    (hstep:∀ i xs s,i < n -> I i xs s ->
     SafeSimRun image s (f i) m (fun t a c => I (i+1) (xs ++ [a]) t /\ Cost c K B)) :
    ∀ k i xs s,i+k=n -> I i xs s ->
     SafeSimRun image s (seqM f k i) (k*m)
      (fun t as c => I n (xs ++ as) t /\ Cost c (k*K) (k*B)):=by
 intro k
 induction k with
 | zero =>
  intro i xs s hi hI
  refine (SafeSimRun.of_steps_val [] (SafeSteps.refl s)).conseq (by om) ?_
  rintro t a c ⟨rfl,rfl,rfl⟩ _
  obtain rfl:i=n:=by om
  exact ⟨by simpa using hI,by simp [Cost]⟩
 | succ k ih =>
  intro i xs s hi hI
  rw [seqM]
  refine (SafeSimRun.bind_flat (m₂:=k*m) (hstep i xs s (by om) hI)
   (fun t a c ⟨h1,h2⟩ _ => ?_)).conseq (by rw [Nat.succ_mul];om) (fun _ _ _ h _ => h)
  have h3:=(ih (i+1) (xs ++ [a]) t (by om) h1).map (fun as => a :: as)
  rw [map_eq_bind_pure_comp] at h3
  refine h3.conseq le_rfl ?_
  rintro u as c' ⟨as',⟨h4,h5⟩,rfl⟩ _
  refine ⟨by simpa using h4,ht_cost_mono (ht_cost_add h2 h5) ?_ ?_⟩ <;> rw [Nat.succ_mul] <;> om
private theorem bv_ofNat_add_lit (a b:Nat) :
    W64 a+W64 b=W64 (a+b) :=
 bv_ofNat_add a b
private theorem bv_sub1 (n:Nat) :
    W64 (n+1)+18446744073709551615#64=W64 n:=by
 rw [← bv_ofNat_add,BitVec.add_assoc,show (W64 1)+18446744073709551615#64=0#64 from rfl,BVZ]
private theorem bv_add8  (a:Nat):W64 a+8#64 =W64 (a+8) :=bv_ofNat_add a 8
private theorem bv_add16 (a:Nat):W64 a+16#64=W64 (a+16):=bv_ofNat_add a 16
private theorem bv_add24 (a:Nat):W64 a+24#64=W64 (a+24):=bv_ofNat_add a 24
private theorem bv_add32 (a:Nat):W64 a+32#64=W64 (a+32):=bv_ofNat_add a 32
private theorem bv_add1  (a:Nat):W64 a+1#64 =W64 (a+1) :=bv_ofNat_add a 1
private theorem bv_sub4_step (k:Nat) :
    W64 (0x4000+4*(k+1))+18446744073709551612#64=W64 (0x4000+4*k):=by
 have h1:W64 (0x4000+4*(k+1))=W64 (0x4000+4*k)+4#64:=by
  rw [show 0x4000+4*(k+1)=(0x4000+4*k)+4 by om,← bv_ofNat_add]
 rw [h1,BitVec.add_assoc,show (4#64:Word)+18446744073709551612#64=0#64 from rfl,BVZ]
def NatAt (s:MachineState) (a v:Nat):Prop :=
 v < P_F /\
 s.getMem (W64 a)=W64 v /\
 s.getMem (W64 (a+8))=W64 (v / 2 ^ 64) /\
 s.getMem (W64 (a+16))=W64 (v / 2 ^ 128)
theorem NatAt.of_memEq {s t:MachineState} {a v:Nat} (h:NatAt s a v)
    (hm:∀ k < 3,t.getMem (W64 (a+8*k))=s.getMem (W64 (a+8*k))) :
    NatAt t a v :=
 ⟨h.1,(hm 0 (by dc)).trans h.2.1,(hm 1 (by dc)).trans h.2.2.1,(hm 2 (by dc)).trans h.2.2.2⟩
theorem NatAt.toNodeAt {s:MachineState} {a v:Nat} (h:NatAt s a v) :
    NodeAt s (W64 a) (BitVec.ofNat 129 v):=by
 have hv129:v < 2 ^ 129:=h.1.trans (by decide:P_F < 2 ^ 129)
 have hto:(BitVec.ofNat 129 v).toNat=v:=by
  rw [BVO,NML hv129]
 refine ⟨?_,?_,?_⟩
 · rw [h.2.1];unfold nodeLo0;apply BVE
   simp only [BitVec.extractLsb'_toNat,BVO,hto,Nat.shiftRight_zero]
 · rw [bv_ofNat_add,h.2.2.1];unfold nodeLo1;apply BVE
   simp only [BitVec.extractLsb'_toNat,BVO,hto,Nat.shiftRight_eq_div_pow]
 · rw [bv_ofNat_add,h.2.2.2];unfold nodeHiBit;apply BVE
   have hbit:(BitVec.ofNat 129 v).getLsbD 128=decide (v / 2 ^ 128=1):=by
    rw [BitVec.getLsbD_ofNat,decide_eq_true (by decide:128 < 129),Bool.true_and,
     Nat.testBit_eq_decide_div_mod_eq]
    have hdiv:v / 2 ^ 128=0 \/ v / 2 ^ 128=1:=by om
    rcases hdiv with hd | hd <;> rw [hd]
   rw [hbit]
   have hdiv:v / 2 ^ 128=0 \/ v / 2 ^ 128=1:=by om
   rcases hdiv with hd | hd <;> rw [hd] <;> dc
def Words32At (s:MachineState) (base:Nat) (ws:List Nat):Prop :=
 (∀ w ∈ ws,w < 2 ^ 32) /\
 ∀ j < ws.length,(s.getWord32 (W64 (base+4*j))).toNat=ws.getD j 0
def wordValue32:List Nat -> Nat
 | [] => 0
 | w :: ws => w+2 ^ 32*wordValue32 ws
private theorem wordValue32_append (a b:List Nat) :
    wordValue32 (a ++ b)=wordValue32 a+(2 ^ 32) ^ a.length*wordValue32 b:=by
 induction a with
 | nil => simp [wordValue32]
 | cons x xs ih =>
  rw [List.cons_append,wordValue32,ih,wordValue32,List.length_cons,pow_succ]
  ring
private theorem word32_of_writeHash (ans:BitVec 256) (s:MachineState) (base:Nat)
    (hx12:s.getReg .x12=W64 base)
    (h8:base % 8=0) (hhi:base+32 ≤ MEMORY_BYTES)
    (j:Nat) (hj:j < 8) :
    ((writeHash s ans).getWord32 (W64 (base+4*j))).toNat=ans.toNat / 2 ^ (32*j) % 2 ^ 32:=by
 have hmb:=mem_bytes_val_ht
 have hal:alignToDword (W64 (base+4*j))=W64 (base+8*(j / 2)):=by
  apply BVE
  rw [alignToDword_toNat,BVN (by om),BVN (by om)]
  om
 have hbo:byteOffset (W64 (base+4*j)) / 4=j % 2:=by
  rw [byteOffset_eq,BVN (by om)];om
 have hw:=writeHash_getMem_words s ans
 rw [hx12] at hw
 have hmem:(writeHash s ans).getMem (W64 (base+8*(j / 2)))=ans.extractLsb' (64*(j / 2)) 64:=by
  have hq:j / 2 < 4:=by om
  interval_cases (j / 2)
  · simpa using hw.1
  · rw [← bv_ofNat_add];exact hw.2.1
  · rw [← bv_ofNat_add];exact hw.2.2.1
  · rw [← bv_ofNat_add];exact hw.2.2.2
 rw [MachineState.getWord32,hal,hbo,hmem]
 have hw_val:(ans.extractLsb' (64*(j / 2)) 64).toNat=ans.toNat / 2 ^ (64*(j / 2)) % 2 ^ 64:=by
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
 simp only [extractWord32,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
  Nat.shiftRight_eq_div_pow,hw_val]
 have hmod:j % 2=0 \/ j % 2=1:=by om
 rcases hmod with hm | hm
 · rw [hm]
   have hpow:64*(j / 2)=32*j:=by om
   rw [hpow];simp only [Nat.zero_mul,pow_zero,Nat.div_one]
   have:(2:Nat) ^ 32 ∣ 2 ^ 64:=⟨2 ^ 32,by decide⟩
   exact Nat.mod_mod_of_dvd _ this
 · rw [hm]
   have hpow:64*(j / 2)+32=32*j:=by om
   have hsplit:(2:Nat) ^ 64=2 ^ 32*2 ^ 32:=by dc
   simp only [Nat.one_mul]
   rw [hsplit,Nat.mod_mul_left_div_self,Nat.div_div_eq_div_mul,← pow_add,hpow,Nat.mod_mod]
private def ansWords32 (ans:BitVec 256):List Nat :=
 (List.range 8).map fun j => ans.toNat / 2 ^ (32*j) % 2 ^ 32
private theorem ansWords32_len (ans:BitVec 256):(ansWords32 ans).length=8:=by
 simp [ansWords32]
private theorem ansWords32_lt (ans:BitVec 256):∀ w ∈ ansWords32 ans,w < 2 ^ 32:=by
 intro w hw
 simp only [ansWords32,List.mem_map,List.mem_range] at hw
 obtain ⟨_,_,rfl⟩:=hw
 exact Nat.mod_lt _ (by dc)
private theorem wordValue32_ansWords32 (ans:BitVec 256) :
    wordValue32 (ansWords32 ans)=ans.toNat:=by
 have hlt:=ans.isLt
 have hrg:List.range 8=[0,1,2,3,4,5,6,7]:=rfl
 rw [ansWords32,hrg]
 simp only [List.map_cons,List.map_nil,wordValue32]
 om
private theorem wordValue32_flatMap_ansWords32 (as:List (BitVec 256)) :
    wordValue32 (as.flatMap ansWords32)=joinAns as:=by
 induction as with
 | nil => rfl
 | cons a as ih =>
  rw [List.flatMap_cons,wordValue32_append,wordValue32_ansWords32,ansWords32_len,ih,
   joinAns,show (2 ^ 32:Nat) ^ 8=2 ^ 256 by dc]
shrincs_block htPrfInit:=rawRun { noAlias:=true } (CODE_ht_tree.take 15) (HT 0) 20
shrincs_block htPrfPre :=rawRun {} ((CODE_ht_tree.drop 15).take 1) (HT 15) 4
shrincs_block htPrfPost:=rawRun {} ((CODE_ht_tree.drop 17).take 3) (HT 17) 8
private theorem ht_prf_hdr_eq (i:Nat) (hi:i < 166) :
    W64 (0x3001+i*0x10000)=packHdr0 TAG_PRF 0 3 i 0 0 0:=by
 unfold packHdr0 TAG_PRF
 apply BVE
 simp only [BVO]
 om
private theorem ht_prf_query (s:MachineState) (seed:BitVec 128) (i:Nat) (hi:i < 166)
    (h10:s.getReg .x10=0x1000#64) (h11:s.getReg .x11=64#64)
    (hw0:s.getMem 0x1000#64=W64 (0x3001+i*0x10000))
    (hw1:s.getMem 0x1008#64=0#64)
    (hw2:s.getMem 0x1010#64=seed.extractLsb' 0 64)
    (hw3:s.getMem 0x1018#64=seed.extractLsb' 64 64)
    (hz:∀ k < 4,s.getMem (W64 (0x1020+8*k))=0#64) :
    hashInput s=wireHtCall 3 0 i seed:=by
 rw [wireHtCall,wirePrfHt,wirePrf]
 apply hashInput_eq_mkQuery s 0x1000#64 1 le_rfl _ h10 h11 (by dc) (by dc)
 intro j hj
 change j < 8 at hj
 interval_cases j
 · simpa [ht_prf_hdr_eq i hi] using hw0
 · exact hw1
 · exact hw2
 · exact hw3
 · exact hz 0 (by dc)
 · exact hz 1 (by dc)
 · exact hz 2 (by dc)
 · exact hz 3 (by dc)
theorem s54_ht_prf_safe (s:MachineState) (seed:BitVec 128)
    (hpc:s.pc=S54_PC_ht_tree) (hx2:s.getReg .x2=0xfffd30#64) (hx3:s.getReg .x3=0x1000#64)
    (hsk:SkSeedInMem s seed)
    (hz1020:∀ k < 4,s.getMem (W64 (0x1020+8*k))=0#64) :
    SafeSimRun s54KgImage s (seqM (fun i => hQuery (wireHtCall 3 0 i seed)) 166 0) 900
     fun u as c =>
      u.pc=HT 20 /\ u.getReg .x2=0xfffd30#64 /\ u.getReg .x3=0x1000#64 /\
      u.getReg .x18=0x4000#64 /\ u.getReg .x9=0x54c0#64 /\
      as.length=166 /\ Words32At u 0x4000 (as.flatMap ansWords32) /\
      u.getMem 0x1008#64=0#64 /\
      (∀ k < 4,u.getMem (W64 (0x1020+8*k))=0#64) /\
      MemEqOutside [(0x1000,0x1020),(0x4000,0x54c0)] s u /\
      Cost c 900 166:=by
 have hmb:=mem_bytes_val_ht;have hvl:=vm_lo_val_ht
 have hinit:=symRun_safe_sound htPrfInit (CodeAt.sub codeAt_ht_tree 0 15 (by dc)) s hpc (by
  simp only [Result.obligsSafe,htPrfInit.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hx3]
  exact ⟨by dc,by dc,by decide⟩)
 have hu0_pc:(htPrfInit.res.toState s).pc=HT 15:=rfl
 have hu0_x2:(htPrfInit.res.toState s).getReg .x2=0xfffd30#64:=hx2
 have hu0_x3:(htPrfInit.res.toState s).getReg .x3=0x1000#64:=hx3
 have hu0_x5:(htPrfInit.res.toState s).getReg .x5=0#64:=rfl
 have hu0_x6:(htPrfInit.res.toState s).getReg .x6=W64 (0x3001+0*0x10000):=rfl
 have hu0_x7:(htPrfInit.res.toState s).getReg .x7=0x10000#64:=rfl
 have hu0_x9:(htPrfInit.res.toState s).getReg .x9=0x54c0#64:=rfl
 have hu0_x10:(htPrfInit.res.toState s).getReg .x10=0x1000#64:=by
  simp only [Result.toState,SGR,htPrfInit.res,RegFile.get,E.eval,BinOp.eval,hx3]
 have hu0_x11:(htPrfInit.res.toState s).getReg .x11=64#64:=rfl
 have hu0_x12:(htPrfInit.res.toState s).getReg .x12=0x4000#64:=rfl
 have hu0_x18:(htPrfInit.res.toState s).getReg .x18=0x4000#64:=rfl
 have hu0_m8:(htPrfInit.res.toState s).getMem 0x1008#64=0#64:=by
  simp only [Result.toState,SGM,htPrfInit.res,memEval_cons,memEval_nil,Addr.eval,E.eval,hx3]
  rw [if_neg (by dc),if_neg (by dc),if_pos (by dc)]
 have hu0_m10:(htPrfInit.res.toState s).getMem 0x1010#64=seed.extractLsb' 0 64:=by
  simp only [Result.toState,SGM,htPrfInit.res,memEval_cons,memEval_nil,Addr.eval,E.eval,hx3]
  rw [if_neg (by dc),if_pos (by dc)]
  exact hsk.1
 have hu0_m18:(htPrfInit.res.toState s).getMem 0x1018#64=seed.extractLsb' 64 64:=by
  simp only [Result.toState,SGM,htPrfInit.res,memEval_cons,memEval_nil,Addr.eval,E.eval,hx3]
  rw [if_pos (by dc)]
  exact hsk.2
 have hu0_out:MemEqOutside [(0x1000,0x1020),(0x4000,0x54c0)] s (htPrfInit.res.toState s):=by
  intro a ha
  have h1:a.toNat < 0x1000 \/ 0x1020 ≤ a.toNat:=ha (0x1000,0x1020) (by simp)
  simp only [Result.toState,SGM,htPrfInit.res,memEval_cons,memEval_nil,Addr.eval,E.eval,hx3]
  rw [if_neg (by intro h;have:=congrArg BitVec.toNat h;simp at this;om),
   if_neg (by intro h;have:=congrArg BitVec.toNat h;simp at this;om),
   if_neg (by intro h;have:=congrArg BitVec.toNat h;simp at this;om)]
 generalize htPrfInit.res.toState s=u0 at hinit hu0_pc hu0_x2 hu0_x3 hu0_x5 hu0_x6 hu0_x7 hu0_x9 hu0_x10 hu0_x11 hu0_x12 hu0_x18 hu0_m8 hu0_m10 hu0_m18 hu0_out
 let Inv:Nat -> List (BitVec 256) -> MachineState -> Prop:=fun i as t =>
  t.pc=(if i < 166 then HT 15 else HT 20) /\
  t.getReg .x2=0xfffd30#64 /\ t.getReg .x3=0x1000#64 /\ t.getReg .x5=0#64 /\
  t.getReg .x6=W64 (0x3001+i*0x10000) /\
  t.getReg .x7=0x10000#64 /\ t.getReg .x9=0x54c0#64 /\
  t.getReg .x10=0x1000#64 /\ t.getReg .x11=64#64 /\
  t.getReg .x12=W64 (0x4000+32*i) /\
  t.getReg .x18=0x4000#64 /\
  t.getMem 0x1008#64=0#64 /\
  t.getMem 0x1010#64=seed.extractLsb' 0 64 /\
  t.getMem 0x1018#64=seed.extractLsb' 64 64 /\
  (∀ k < 4,t.getMem (W64 (0x1020+8*k))=0#64) /\
  as.length=i /\ Words32At t 0x4000 (as.flatMap ansWords32) /\
  MemEqOutside [(0x1000,0x1020),(0x4000,0x54c0)] s t
 have hloop:=safeSeqM_run (image:=s54KgImage) (f:=fun i => hQuery (wireHtCall 3 0 i seed))
  (I:=Inv) (n:=166) (m:=5) (K:=5) (B:=1) (fun i as t hi hI => by
   obtain ⟨tpc,tx2,tx3,tx5,tx6,tx7,tx9,tx10,tx11,tx12,tx18,tm8,tm10,tm18,tz,hlen,hws,hout⟩:=hI
   rw [if_pos hi] at tpc
   have hpre:=symRun_safe_sound htPrfPre (CodeAt.sub codeAt_ht_tree 15 1 (by dc)) t tpc (by
    simp only [Result.obligsSafe,htPrfPre.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,tx3]
    dc)
   have ht1_pc:(htPrfPre.res.toState t).pc=HT 16:=rfl
   have ht1_reg:∀ r,(htPrfPre.res.toState t).getReg r=t.getReg r:=fun r =>
    (SymState.regsPreserved (clob:=[]) rfl t (htPrfPre.res.pc.eval t)) r (by simp)
   have ht1_m0:(htPrfPre.res.toState t).getMem 0x1000#64=W64 (0x3001+i*0x10000):=by
    simp only [Result.toState,SGM,htPrfPre.res,memEval_cons,memEval_nil,Addr.eval,E.eval,tx3,tx6];rfl
   have ht1_mne:∀ a:Word,a ≠ 0x1000#64 -> (htPrfPre.res.toState t).getMem a=t.getMem a:=fun a hne => by
    simp only [Result.toState,SGM,htPrfPre.res,memEval_cons,memEval_nil,Addr.eval,E.eval,tx3,BVZ]
    rw [if_neg hne]
   generalize htPrfPre.res.toState t=t1 at hpre ht1_pc ht1_reg ht1_m0 ht1_mne
   have hfec:fetch s54KgImage t1=some (.base .ECALL):=by
    rw [CodeAt.fetch_at codeAt_ht_tree 16 0x73#32 rfl t1 ht1_pc];rfl
   have hvalid:hashArgumentsValid t1=true:=by
    unfold hashArgumentsValid rangeValid
    rw [ht1_reg .x10,ht1_reg .x11,ht1_reg .x12,tx10,tx11,tx12]
    simp only [Bool.and_eq_true,decide_eq_true_eq,
     BVN (show 0x4000+32*i < 2 ^ 64 by om),
     show (0x1000#64:Word).toNat=0x1000 from rfl,show (64#64:Word).toNat=64 from rfl,hmb]
    and_intros <;> (first | decide | om)
   have hsafe:SafeHash t1:=by
    unfold SafeHash
    rw [ht1_reg .x10,ht1_reg .x11,ht1_reg .x12,tx10,tx11,tx12]
    rw [BVN (show 0x4000+32*i < 2 ^ 64 by om)]
    exact ⟨Or.inl (by dc),Or.inl (by om)⟩
   have hq:hashInput t1=wireHtCall 3 0 i seed :=
    ht_prf_query t1 seed i hi ((ht1_reg .x10).trans tx10) ((ht1_reg .x11).trans tx11) ht1_m0
     ((ht1_mne _ (by dc)).trans tm8) ((ht1_mne _ (by dc)).trans tm10)
     ((ht1_mne _ (by dc)).trans tm18)
     (fun k hk => (ht1_mne _ (by intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om)] at this;simp at this;om)).trans (tz k hk))
   have hec:=SafeSimRun.of_hash hfec ((ht1_reg .x5).trans tx5) hvalid hsafe hq ⟨by rw [ht1_pc];dc,by rw [ht1_pc];intro h;exact absurd h (by dc)⟩
   refine (SafeSimRun.steps_then hpre hec).then_steps_var (M:=3) ?_
   rintro t2 ans c1 ⟨c1',⟨rfl,rfl⟩,_,rfl⟩ _
   have ht2_pc:(writeHash t1 ans).pc=HT 17:=by
    unfold writeHash;change t1.pc+4#64=HT 17;rw [ht1_pc];dc
   have ht2_reg:∀ r,(writeHash t1 ans).getReg r=t.getReg r:=fun r =>
    (writeHash_getReg t1 ans r).trans (ht1_reg r)
   have hpost:=symRun_safe_sound htPrfPost (CodeAt.sub codeAt_ht_tree 17 3 (by dc)) (writeHash t1 ans) ht2_pc trivial
   have ht3_reg:RegsPreserved [.x6,.x12] (writeHash t1 ans) (htPrfPost.res.toState (writeHash t1 ans)):=SymState.regsPreserved rfl (writeHash t1 ans) _
   have ht3_mem:∀ a,(htPrfPost.res.toState (writeHash t1 ans)).getMem a=(writeHash t1 ans).getMem a :=
    SymState.memEq_of_nil rfl (writeHash t1 ans) _
   have ht3_x6:(htPrfPost.res.toState (writeHash t1 ans)).getReg .x6=W64 (0x3001+(i+1)*0x10000):=by
    simp only [Result.toState,SGR,htPrfPost.res,RegFile.get,E.eval,BinOp.eval,ht2_reg,tx6,tx7]
    apply BVE;simp [BVA,BVO];om
   have ht3_x12:(htPrfPost.res.toState (writeHash t1 ans)).getReg .x12=W64 (0x4000+32*(i+1)):=by
    simp only [Result.toState,SGR,htPrfPost.res,RegFile.get,E.eval,BinOp.eval,ht2_reg,tx12]
    apply BVE;simp [BVA,BVO];om
   have ht3_pc:(htPrfPost.res.toState (writeHash t1 ans)).pc=if i+1 < 166 then HT 15 else HT 20:=by
    simp only [Result.toState,SPC,htPrfPost.res,E.eval,CmpOp.eval,BinOp.eval,ht2_reg,tx12,tx9]
    have hadd:W64 (0x4000+32*i)+32#64=W64 (0x4000+32*(i+1)):=by
     apply BVE;simp [BVA,BVO];om
    rw [hadd,show BitVec.ult (W64 (0x4000+32*(i+1))) 0x54c0#64=decide (i+1 < 166) by
     simp only [BitVec.ult,BVN (show 0x4000+32*(i+1) < 2 ^ 64 by om),
      show (0x54c0#64:Word).toNat=0x54c0 from rfl];by_cases h:i+1 < 166 <;> simp [h,show (0x4000+32*(i+1) < 0x54c0) <-> i+1 < 166 by om]]
    by_cases hlt:i+1 < 166 <;> simp only [hlt,decide_true,decide_false,ite_true,ite_false] <;> dc
   have ht2_out:∀ a:Word,a.toNat < 0x4000+32*i \/ 0x4000+32*(i+1) ≤ a.toNat ->
       (writeHash t1 ans).getMem a=t1.getMem a:=fun a ha => by
    apply writeHash_getMem_ne
    · rw [ht1_reg .x12,tx12];intro h;rw [h,BVN (by om)] at ha;om
    · rw [ht1_reg .x12,tx12];intro h;rw [h,BVA,BVN (by om),show (8#64:Word).toNat=8 from rfl] at ha;om
    · rw [ht1_reg .x12,tx12];intro h;rw [h,BVA,BVN (by om),show (16#64:Word).toNat=16 from rfl] at ha;om
    · rw [ht1_reg .x12,tx12];intro h;rw [h,BVA,BVN (by om),show (24#64:Word).toNat=24 from rfl] at ha;om
   generalize htPrfPost.res.toState (writeHash t1 ans)=t3 at hpost ht3_reg ht3_mem ht3_x6 ht3_x12 ht3_pc
   refine ⟨3,3,t3,le_rfl,hpost,?_,?_⟩
   · refine ⟨ht3_pc,(ht3_reg .x2 (by dc)).trans ((ht2_reg .x2).trans tx2),
      (ht3_reg .x3 (by dc)).trans ((ht2_reg .x3).trans tx3),
      (ht3_reg .x5 (by dc)).trans ((ht2_reg .x5).trans tx5),
      ht3_x6,(ht3_reg .x7 (by dc)).trans ((ht2_reg .x7).trans tx7),
      (ht3_reg .x9 (by dc)).trans ((ht2_reg .x9).trans tx9),
      (ht3_reg .x10 (by dc)).trans ((ht2_reg .x10).trans tx10),
      (ht3_reg .x11 (by dc)).trans ((ht2_reg .x11).trans tx11),
      ht3_x12,(ht3_reg .x18 (by dc)).trans ((ht2_reg .x18).trans tx18),
      (ht3_mem _).trans ((ht2_out _ (Or.inl (by simp;om))).trans ((ht1_mne _ (by dc)).trans tm8)),
      (ht3_mem _).trans ((ht2_out _ (Or.inl (by simp;om))).trans ((ht1_mne _ (by dc)).trans tm10)),
      (ht3_mem _).trans ((ht2_out _ (Or.inl (by simp;om))).trans ((ht1_mne _ (by dc)).trans tm18)),
      fun k hk => (ht3_mem _).trans ((ht2_out _ (Or.inl (by rw [BVN (by om)];om))).trans
       ((ht1_mne _ (by intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om)] at this;simp at this;om)).trans (tz k hk))),
      by simp [hlen],?_,?_⟩
     · refine ⟨fun w hw => ?_,fun j hj => ?_⟩
       · rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at hw
         rcases hw with hw | hw
         · exact hws.1 w hw
         · exact ansWords32_lt ans w hw
       · rw [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hj ⊢
         have hfl_len:(as.flatMap ansWords32).length=8*i:=by
          rw [List.length_flatMap,show (as.map fun x => (ansWords32 x).length)=List.replicate as.length 8 by
           simp [ansWords32_len],List.sum_replicate,smul_eq_mul,hlen,Nat.mul_comm]
         by_cases hji:j < 8*i
         · have heq:(as.flatMap ansWords32 ++ ansWords32 ans).getD j 0=(as.flatMap ansWords32).getD j 0:=by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append];om),
             List.getElem_append_left (by om),List.getD_eq_getElem _ _ (by om)]
           rw [heq,← hws.2 j (by om)]
           unfold MachineState.getWord32
           rw [ht3_mem,ht2_out _ (Or.inl (by rw [alignToDword_toNat,BVN (by om)];om)),
            ht1_mne _ (by intro h;have:=congrArg BitVec.toNat h;rw [alignToDword_toNat,BVN (by om)] at this;simp at this;om)]
         · have hj_hi:j - 8*i < 8:=by rw [List.length_append,hfl_len,ansWords32_len] at hj;om
           have heq:(as.flatMap ansWords32 ++ ansWords32 ans).getD j 0=(ansWords32 ans).getD (j - 8*i) 0:=by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append,hfl_len,ansWords32_len];om),
             List.getElem_append_right (by om),List.getD_eq_getElem _ _ (by rw [ansWords32_len];om)]
            congr 1;om
           rw [heq]
           have h32:=word32_of_writeHash ans t1 (0x4000+32*i) ((ht1_reg .x12).trans tx12) (by om) (by om) (j - 8*i) hj_hi
           have ha_eq:0x4000+4*j=0x4000+32*i+4*(j - 8*i):=by om
           have hw_eq:(t3.getWord32 (W64 (0x4000+4*j))).toNat =
               ((writeHash t1 ans).getWord32 (W64 (0x4000+32*i+4*(j - 8*i)))).toNat:=by
            rw [ha_eq];unfold MachineState.getWord32;rw [ht3_mem]
           rw [hw_eq,h32,List.getD_eq_getElem _ _ (by rw [ansWords32_len];exact hj_hi)]
           simp [ansWords32]
     · intro a ha
       have ha1:a.toNat < 0x1000 \/ 0x1020 ≤ a.toNat:=ha (0x1000,0x1020) (by simp)
       have ha2:a.toNat < 0x4000 \/ 0x54c0 ≤ a.toNat:=ha (0x4000,0x54c0) (by simp)
       rw [ht3_mem,ht2_out a (by om),ht1_mne a (by intro h;rw [h] at ha1;simp at ha1),hout a ha]
   · have hq_blk:(wireHtCall 3 0 i seed).blocks=1:=rfl
     simp only [Cost,ExecCost.add,hq_blk,show htPrfPre.res.cycles=1 from rfl];om)
  166 0 [] u0 rfl
  ⟨hu0_pc,hu0_x2,hu0_x3,hu0_x5,hu0_x6,hu0_x7,hu0_x9,hu0_x10,hu0_x11,hu0_x12,hu0_x18,
   hu0_m8,hu0_m10,hu0_m18,
   fun k hk => (hu0_out _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1020) \/ r=(0x4000,0x54c0)) with rfl | rfl <;> (rw [BVN (by om)];om))).trans (hz1020 k hk),
   rfl,⟨by simp,fun _ h => by simp at h⟩,hu0_out⟩
 refine (SafeSimRun.steps_then hinit hloop).conseq (by dc) ?_
 rintro u as c ⟨c',⟨⟨hpc',hx2',hx3',_,_,_,hx9',_,_,_,hx18',hm8',_,_,hz',hlen',hws',hout'⟩,hcost'⟩,_,rfl⟩ _
 rw [if_neg (by dc)] at hpc'
 refine ⟨hpc',hx2',hx3',hx18',hx9',hlen',hws',hm8',hz',hout',?_⟩
 simp only [Cost,ExecCost.add,show htPrfInit.res.cycles=15 from rfl,Nat.zero_add] at hcost' ⊢
 om
shrincs_block htCoefInit:=rawRun {} ((CODE_ht_tree.drop 20).take 3) (HT 20) 6
shrincs_block htCoefPre :=rawRun {} ((CODE_ht_tree.drop 23).take 8) (HT 23) 12
shrincs_block htCoefStep:=rawRun {} ((CODE_ht_tree.drop 34).take 2) (HT 34) 6
shrincs_block htCoefPost:=rawRun {} ((CODE_ht_tree.drop 36).take 5) (HT 36) 10
private theorem setWord32_getWord32_self (s:MachineState) (a:Nat) (v:Nat)
    (ha:a % 4=0) (hlt:a+4 ≤ MEMORY_BYTES) (hv:v < 2 ^ 32) :
    ((s.setWord32 (W64 a) (BitVec.ofNat 32 v)).getWord32 (W64 a)).toNat=v:=by
 have hmb:=mem_bytes_val_ht
 have hbo:byteOffset (W64 a) / 4=0 \/ byteOffset (W64 a) / 4=1:=by
  rw [byteOffset_eq,BVN (by om)];om
 unfold MachineState.getWord32 MachineState.setWord32
 rw [MachineState.getMem_setMem_eq]
 rcases hbo with h0 | h1
 · rw [h0]
   have hr:=replaceWord32_0_toNat (s.getMem (alignToDword (W64 a))) (BitVec.ofNat 32 v)
   simp only [extractWord32,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_zero,Nat.zero_mul,hr,BVO,NML hv]
   om
 · rw [h1]
   have hr:=replaceWord32_1_toNat (s.getMem (alignToDword (W64 a))) (BitVec.ofNat 32 v)
   simp only [extractWord32,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.one_mul,hr,BVO,NML hv]
   have hlt':(s.getMem (alignToDword (W64 a))).toNat % 2 ^ 32 < 2 ^ 32:=Nat.mod_lt _ (by dc)
   om
private theorem setWord32_getWord32_ne (s:MachineState) (a b:Nat) (v:BitVec 32)
    (ha:a % 4=0) (hb:b % 4=0) (hlt1:a+4 ≤ MEMORY_BYTES) (hlt2:b+4 ≤ MEMORY_BYTES) (hne:a ≠ b) :
    (s.setWord32 (W64 a) v).getWord32 (W64 b)=s.getWord32 (W64 b):=by
 have hmb:=mem_bytes_val_ht
 unfold MachineState.getWord32 MachineState.setWord32
 by_cases hal:alignToDword (W64 b)=alignToDword (W64 a)
 · rw [hal,MachineState.getMem_setMem_eq]
   have hdiv:b / 8=a / 8:=by
    have:=congrArg BitVec.toNat hal
    rw [alignToDword_toNat,alignToDword_toNat,BVN (by om),BVN (by om)] at this
    om
   have hba:byteOffset (W64 a) / 4 ≠ byteOffset (W64 b) / 4:=by
    rw [byteOffset_eq,byteOffset_eq,BVN (by om),BVN (by om)];om
   have h1:byteOffset (W64 a) / 4=0 \/ byteOffset (W64 a) / 4=1:=by
    rw [byteOffset_eq,BVN (by om)];om
   have h2:byteOffset (W64 b) / 4=0 \/ byteOffset (W64 b) / 4=1:=by
    rw [byteOffset_eq,BVN (by om)];om
   rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
   · exact absurd (h1.trans h2.symm) hba
   · rw [h1,h2];apply BVE
     simp only [extractWord32,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Nat.one_mul,replaceWord32_0_toNat]
     have:=v.isLt;om
   · rw [h1,h2];apply BVE
     simp only [extractWord32,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      Nat.shiftRight_zero,Nat.zero_mul,replaceWord32_1_toNat]
     have:=(s.getMem (alignToDword (W64 a))).isLt;om
   · exact absurd (h1.trans h2.symm) hba
 · rw [MachineState.getMem_setMem_ne hal]
private theorem s54_ht_div_inner (ws:List Nat) (hlen:ws.length=1328)
    (k:Nat) (hk:k < 1328) :
    ∀ (s:MachineState) (acc:Nat) (qs:List Nat),
     s.pc=HT 31 -> acc < P_F ->
     s.getReg .x18=0x4000#64 -> s.getReg .x13=W64 (2 ^ 32) ->
     s.getReg .x15=0#64 -> s.getReg .x16=0#64 ->
     s.getReg .x21=W64 (0x4000+4*k) ->
     NatRegs s .x10 .x11 .x12 acc ->
     qs.length=1327 - k ->
     Words32At s 0x4000 (ws.take (k+1) ++ qs) ->
     (∀ w ∈ ws,w < 2 ^ 32) ->
     ∃ t steps cyc qs',steps ≤ 52*(k+1) /\ cyc ≤ 80*(k+1) /\
      SafeSteps s54KgImage s steps cyc t /\
      t.pc=HT 36 /\ qs'.length=1328 /\
      Words32At t 0x4000 qs' /\
      wordValue32 qs'*P_F+((acc*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1))) % P_F) =
       acc*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1)) +
       wordValue32 qs*P_F*(2 ^ 32) ^ (k+1) /\
      NatRegs t .x10 .x11 .x12 ((acc*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1))) % P_F) /\
      RegsPreserved ([.x1,.x14,.x21] ++ s54Mm43Clob) s t /\
      MemEqOutside [(0x4000,0x54c0)] s t:=by
 have hmb:=mem_bytes_val_ht;have hvl:=vm_lo_val_ht
 induction k with
 | zero =>
  intro s acc qs hpc hacc hx18 hx13 hx15 hx16 hx21 hA hqlen hws hwb
  have hlt0:0 < ws.length:=by om
  have hw0_lt:ws.getD 0 0 < 2 ^ 32:=by
   rw [List.getD_eq_getElem _ _ hlt0];exact hwb _ (List.getElem_mem hlt0)
  have hf_lwu:fetch s54KgImage s=some (.base (.LWU .x14 .x21 0#12)):=by
   rw [CodeAt.fetch_at codeAt_ht_tree 31 0xae703#32 rfl s hpc];rfl
  have hv_lwu:safeAccessValid (s.getReg .x21+signExtend12 0#12) 4=true:=by
   rw [hx21,show signExtend12 0#12=0#64 from rfl,BVZ]
   exact ok_sub_lo (a:=0x4000) (w:=4) (by dc) (by dc)
  have st1:=SafeSteps.of_lwu hf_lwu hv_lwu
  set u1:=((s.setReg .x14 ((s.getWord32 (s.getReg .x21+signExtend12 0#12)).zeroExtend 64)).setPC (s.pc+4#64)) with hu1_def
  have hu1_pc:u1.pc=HT 32:=by rw [hu1_def];change s.pc+4#64=HT 32;rw [hpc];dc
  have hu1_x14:u1.getReg .x14=W64 (ws.getD 0 0):=by
   simp only [hu1_def,MGR,MachineState.getReg_setReg_eq (r:=.x14) (by dc),
    hx21,show signExtend12 0#12=0#64 from rfl,BVZ]
   have h0:=hws.2 0 (by simp [hlen])
   rw [List.getD_eq_getElem _ _ (by simp [hlen]),List.getElem_append_left (by simp [hlen]),
    List.getElem_take,← List.getD_eq_getElem _ _ hlt0] at h0
   apply BVE
   rw [BitVec.toNat_setWidth,NML (lt_trans (BitVec.isLt _) (by dc)),
    BVN (by om)]
   exact h0
  have hu1_reg_ne:∀ r,r ≠ .x14 -> u1.getReg r=s.getReg r:=fun r hr => by
   simp only [hu1_def,MGR,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hu1_mem:∀ a,u1.getMem a=s.getMem a:=fun _ => rfl
  obtain ⟨u2,st2,hu2_pc,_,hu2_ra,ru2,mu2⟩:=s54_call_safe (CodeAt.sub codeAt_ht_tree 32 1 (by dc))
   (tgt:=S54_PC_mulmod43) (off:=BitVec.ofInt 21 (-740)) rfl (by dc) u1 hu1_pc
  have hw0_P:ws.getD 0 0 < P_F:=lt_trans hw0_lt (by dc)
  have hB2:NatRegs u2 .x14 .x15 .x16 (ws.getD 0 0) :=
   ⟨(ru2 .x14 (by dc)).trans hu1_x14,
    (ru2 .x15 (by dc)).trans ((hu1_reg_ne .x15 (by dc)).trans (hx15.trans (by rw [Nat.div_eq_of_lt (by om)]))),
    (ru2 .x16 (by dc)).trans ((hu1_reg_ne .x16 (by dc)).trans (hx16.trans (by rw [Nat.div_eq_of_lt (by om)])))⟩
  have hA2:NatRegs u2 .x10 .x11 .x12 acc :=
   ⟨(ru2 .x10 (by dc)).trans ((hu1_reg_ne .x10 (by dc)).trans hA.1),
    (ru2 .x11 (by dc)).trans ((hu1_reg_ne .x11 (by dc)).trans hA.2.1),
    (ru2 .x12 (by dc)).trans ((hu1_reg_ne .x12 (by dc)).trans hA.2.2)⟩
  obtain ⟨u3,km,cym,hkm,hcym,st3,hu3_pc,hu3_A,hu3_q,ru3,mu3⟩ :=
   s54_mulmod43_safe u2 hu2_pc acc (2 ^ 32) (ws.getD 0 0) hacc (by dc) hw0_P hA2
    ((ru2 .x13 (by dc)).trans ((hu1_reg_ne .x13 (by dc)).trans hx13)) hB2
  have hu3_pc':u3.pc=HT 33:=by rw [hu3_pc,hu2_ra];dc
  have hu3_x21:u3.getReg .x21=W64 0x4000 :=
   (ru3 .x21 (by dc)).trans ((ru2 .x21 (by dc)).trans ((hu1_reg_ne .x21 (by dc)).trans hx21))
  have hf_sw:fetch s54KgImage u3=some (.base (.SW .x21 .x17 0#12)):=by
   rw [CodeAt.fetch_at codeAt_ht_tree 33 0x11aa023#32 rfl u3 hu3_pc'];rfl
  have hv_sw:safeAccessValid (u3.getReg .x21+signExtend12 0#12) 4=true:=by
   rw [hu3_x21,show signExtend12 0#12=0#64 from rfl,BVZ]
   exact ok_sub_lo (a:=0x4000) (w:=4) (by dc) (by dc)
  have st4:=SafeSteps.of_sw hf_sw hv_sw
  obtain ⟨q0,hq0_def⟩:∃ q0,q0=(acc*2 ^ 32+ws.getD 0 0) / P_F:=⟨_,rfl⟩
  have hq0_lt:q0 < 2 ^ 32:=hq0_def ▸ Nat.div_lt_of_lt_mul <| calc
   acc*2 ^ 32+ws.getD 0 0 < acc*2 ^ 32+2 ^ 32:=Nat.add_lt_add_left hw0_lt _
   _=(acc+1)*2 ^ 32:=by ring
   _ ≤ P_F*2 ^ 32:=Nat.mul_le_mul_right _ hacc
   _=2 ^ 32*P_F:=Nat.mul_comm _ _
  have hdm0:q0*P_F+(acc*2 ^ 32+ws.getD 0 0) % P_F=acc*2 ^ 32+ws.getD 0 0:=by
   rw [hq0_def,Nat.mul_comm];exact Nat.div_add_mod _ _
  have hsw_val:(u3.getReg .x17).truncate 32=BitVec.ofNat 32 q0:=by
   rw [hu3_q,hq0_def];apply BVE;simp
  clear hq0_def
  set u4:=(u3.setWord32 (u3.getReg .x21+signExtend12 0#12) ((u3.getReg .x17).truncate 32)).setPC (u3.pc+4#64) with hu4_def
  have hu4_pc:u4.pc=HT 34:=by rw [hu4_def];change u3.pc+4#64=HT 34;rw [hu3_pc'];dc
  have hu4_reg:∀ r,u4.getReg r=u3.getReg r:=fun _ => rfl
  have st5:=symRun_safe_sound htCoefStep (CodeAt.sub codeAt_ht_tree 34 2 (by dc)) u4 hu4_pc trivial
  have hu5_pc:(htCoefStep.res.toState u4).pc=HT 36:=by
   simp only [Result.toState,SPC,htCoefStep.res,E.eval,CmpOp.eval,BinOp.eval,
    hu4_reg,hu3_x21,(ru3 .x18 (by dc)).trans ((ru2 .x18 (by dc)).trans ((hu1_reg_ne .x18 (by dc)).trans hx18))]
   dc
  have ru5:RegsPreserved [.x21] u4 (htCoefStep.res.toState u4):=SymState.regsPreserved rfl u4 _
  have mu5:∀ a,(htCoefStep.res.toState u4).getMem a=u4.getMem a:=SymState.memEq_of_nil rfl u4 _
  generalize htCoefStep.res.toState u4=u5 at st5 hu5_pc ru5 mu5
  have hsw_addr:u3.getReg .x21+signExtend12 0#12=W64 0x4000:=by
   rw [hu3_x21];exact BVZ _
  refine ⟨u5,_,_,q0 :: qs,by simp only [htCoefStep.res];om,by simp only [htCoefStep.res];om,
   (((st1.trans st2).trans st3).trans st4).trans st5,hu5_pc,by simp [hqlen],?_,?_,?_,?_,?_⟩
  · refine ⟨fun w hw => by rcases List.mem_cons.mp hw with rfl | hw;exact hq0_lt;exact hws.1 w (by simp [hw]),
     fun j hj => ?_⟩
    cases j with
    | zero =>
     simp only [List.getD_cons_zero,Nat.mul_zero,Nat.add_zero]
     have h1:u5.getWord32 (W64 0x4000) =
         (u3.setWord32 (W64 0x4000) (BitVec.ofNat 32 q0)).getWord32 (W64 0x4000):=by
      unfold MachineState.getWord32;rw [mu5,hu4_def,MGM,hsw_addr,hsw_val]
     rw [h1]
     exact setWord32_getWord32_self u3 0x4000 q0 (by dc) (by om) hq0_lt
    | succ j' =>
     have h1:u5.getWord32 (W64 (0x4000+4*(j'+1))) =
         s.getWord32 (W64 (0x4000+4*(j'+1))):=by
      have h2:u5.getWord32 (W64 (0x4000+4*(j'+1))) =
          (u3.setWord32 (W64 0x4000) (BitVec.ofNat 32 q0)).getWord32
           (W64 (0x4000+4*(j'+1))):=by
       unfold MachineState.getWord32;rw [mu5,hu4_def,MGM,hsw_addr,hsw_val]
      rw [h2,setWord32_getWord32_ne u3 0x4000 (0x4000+4*(j'+1)) (BitVec.ofNat 32 q0)
       (by dc) (by om) (by om) (by simp [hqlen] at hj;om) (by om)]
      unfold MachineState.getWord32;rw [mu3,mu2,hu1_mem]
     rw [h1]
     have hprev:=hws.2 (j'+1) (by simp [hlen,hqlen] at hj ⊢;om)
     rw [hprev]
     have htk:ws.take 1=[ws.getD 0 0]:=by
      cases ws with | nil => simp at hlen | cons x xs => rfl
     rw [htk];rfl
  · have htk:ws.take 1=[ws.getD 0 0]:=by
     cases ws with | nil => simp at hlen | cons x xs => rfl
    rw [htk,wordValue32,wordValue32,wordValue32,Nat.mul_zero,Nat.add_zero,pow_one]
    calc (q0+2 ^ 32*wordValue32 qs)*P_F+(acc*2 ^ 32+ws.getD 0 0) % P_F
       =q0*P_F+(acc*2 ^ 32+ws.getD 0 0) % P_F+wordValue32 qs*P_F*2 ^ 32:=by ring
     _=acc*2 ^ 32+ws.getD 0 0+wordValue32 qs*P_F*2 ^ 32:=by rw [hdm0]
  · have htk:ws.take 1=[ws.getD 0 0]:=by
     cases ws with | nil => simp at hlen | cons x xs => rfl
    rw [htk,wordValue32,wordValue32,Nat.mul_zero,Nat.add_zero,pow_one]
    exact ⟨(ru5 .x10 (by dc)).trans ((hu4_reg .x10).trans hu3_A.1),
     (ru5 .x11 (by dc)).trans ((hu4_reg .x11).trans hu3_A.2.1),
     (ru5 .x12 (by dc)).trans ((hu4_reg .x12).trans hu3_A.2.2)⟩
  · intro r hr
    exact (ru5 r (not_mem_sub (by dc) hr)).trans <| (hu4_reg r).trans <|
     (ru3 r (not_mem_sub (by dc) hr)).trans <| (ru2 r (not_mem_sub (by dc) hr)).trans <|
     hu1_reg_ne r (fun h => hr (by simp [h]))
  · intro a ha
    have ha':a.toNat < 0x4000 \/ 0x54c0 ≤ a.toNat:=ha (0x4000,0x54c0) (by simp)
    rw [mu5,hu4_def,MGM,hsw_addr]
    unfold MachineState.setWord32
    have hal:alignToDword (W64 0x4000)=0x4000#64:=rfl
    rw [hal,MachineState.getMem_setMem_ne (by intro h;rw [h] at ha';exact absurd ha' (by dc)),mu3,mu2,hu1_mem]
 | succ k ih =>
  intro s acc qs hpc hacc hx18 hx13 hx15 hx16 hx21 hA hqlen hws hwb
  have hlt_k:k+1 < ws.length:=by om
  have hwk_lt:ws.getD (k+1) 0 < 2 ^ 32:=by
   rw [List.getD_eq_getElem _ _ hlt_k];exact hwb _ (List.getElem_mem hlt_k)
  have hf_lwu:fetch s54KgImage s=some (.base (.LWU .x14 .x21 0#12)):=by
   rw [CodeAt.fetch_at codeAt_ht_tree 31 0xae703#32 rfl s hpc];rfl
  have hv_lwu:safeAccessValid (s.getReg .x21+signExtend12 0#12) 4=true:=by
   rw [hx21,show signExtend12 0#12=0#64 from rfl,BVZ]
   exact ok_sub_lo (a:=0x4000+4*(k+1)) (w:=4) (by om) (by om)
  have st1:=SafeSteps.of_lwu hf_lwu hv_lwu
  set u1:=((s.setReg .x14 ((s.getWord32 (s.getReg .x21+signExtend12 0#12)).zeroExtend 64)).setPC (s.pc+4#64)) with hu1_def
  have hu1_pc:u1.pc=HT 32:=by rw [hu1_def];change s.pc+4#64=HT 32;rw [hpc];dc
  have hu1_x14:u1.getReg .x14=W64 (ws.getD (k+1) 0):=by
   simp only [hu1_def,MGR,MachineState.getReg_setReg_eq (r:=.x14) (by dc),
    hx21,show signExtend12 0#12=0#64 from rfl,BVZ]
   have h0:=hws.2 (k+1) (by simp [hlen];om)
   rw [List.getD_eq_getElem _ _ (by simp [hlen];om),List.getElem_append_left (by simp [hlen];om),
    List.getElem_take,← List.getD_eq_getElem _ _ hlt_k] at h0
   apply BVE
   rw [BitVec.toNat_setWidth,NML (lt_trans (BitVec.isLt _) (by dc)),
    BVN (by om)]
   exact h0
  have hu1_reg_ne:∀ r,r ≠ .x14 -> u1.getReg r=s.getReg r:=fun r hr => by
   simp only [hu1_def,MGR,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hu1_mem:∀ a,u1.getMem a=s.getMem a:=fun _ => rfl
  obtain ⟨u2,st2,hu2_pc,_,hu2_ra,ru2,mu2⟩:=s54_call_safe (CodeAt.sub codeAt_ht_tree 32 1 (by dc))
   (tgt:=S54_PC_mulmod43) (off:=BitVec.ofInt 21 (-740)) rfl (by dc) u1 hu1_pc
  have hwk_P:ws.getD (k+1) 0 < P_F:=lt_trans hwk_lt (by dc)
  have hB2:NatRegs u2 .x14 .x15 .x16 (ws.getD (k+1) 0) :=
   ⟨(ru2 .x14 (by dc)).trans hu1_x14,
    (ru2 .x15 (by dc)).trans ((hu1_reg_ne .x15 (by dc)).trans (hx15.trans (by rw [Nat.div_eq_of_lt (by om)]))),
    (ru2 .x16 (by dc)).trans ((hu1_reg_ne .x16 (by dc)).trans (hx16.trans (by rw [Nat.div_eq_of_lt (by om)])))⟩
  have hA2:NatRegs u2 .x10 .x11 .x12 acc :=
   ⟨(ru2 .x10 (by dc)).trans ((hu1_reg_ne .x10 (by dc)).trans hA.1),
    (ru2 .x11 (by dc)).trans ((hu1_reg_ne .x11 (by dc)).trans hA.2.1),
    (ru2 .x12 (by dc)).trans ((hu1_reg_ne .x12 (by dc)).trans hA.2.2)⟩
  obtain ⟨u3,km,cym,hkm,hcym,st3,hu3_pc,hu3_A,hu3_q,ru3,mu3⟩ :=
   s54_mulmod43_safe u2 hu2_pc acc (2 ^ 32) (ws.getD (k+1) 0) hacc (by dc) hwk_P hA2
    ((ru2 .x13 (by dc)).trans ((hu1_reg_ne .x13 (by dc)).trans hx13)) hB2
  have hu3_pc':u3.pc=HT 33:=by rw [hu3_pc,hu2_ra];dc
  have hu3_x21:u3.getReg .x21=W64 (0x4000+4*(k+1)) :=
   (ru3 .x21 (by dc)).trans ((ru2 .x21 (by dc)).trans ((hu1_reg_ne .x21 (by dc)).trans hx21))
  have hf_sw:fetch s54KgImage u3=some (.base (.SW .x21 .x17 0#12)):=by
   rw [CodeAt.fetch_at codeAt_ht_tree 33 0x11aa023#32 rfl u3 hu3_pc'];rfl
  have hv_sw:safeAccessValid (u3.getReg .x21+signExtend12 0#12) 4=true:=by
   rw [hu3_x21,show signExtend12 0#12=0#64 from rfl,BVZ]
   exact ok_sub_lo (a:=0x4000+4*(k+1)) (w:=4) (by om) (by om)
  have st4:=SafeSteps.of_sw hf_sw hv_sw
  obtain ⟨qk,hqk_def⟩:∃ qk,qk=(acc*2 ^ 32+ws.getD (k+1) 0) / P_F:=⟨_,rfl⟩
  obtain ⟨acc',hacc'_def⟩:∃ acc',acc'=(acc*2 ^ 32+ws.getD (k+1) 0) % P_F:=⟨_,rfl⟩
  have hqk_lt:qk < 2 ^ 32:=hqk_def ▸ Nat.div_lt_of_lt_mul <| calc
   acc*2 ^ 32+ws.getD (k+1) 0 < acc*2 ^ 32+2 ^ 32:=Nat.add_lt_add_left hwk_lt _
   _=(acc+1)*2 ^ 32:=by ring
   _ ≤ P_F*2 ^ 32:=Nat.mul_le_mul_right _ hacc
   _=2 ^ 32*P_F:=Nat.mul_comm _ _
  have hacc'_lt:acc' < P_F:=hacc'_def ▸ Nat.mod_lt _ (by dc)
  have hdm:qk*P_F+acc'=acc*2 ^ 32+ws.getD (k+1) 0:=by
   rw [hqk_def,hacc'_def,Nat.mul_comm];exact Nat.div_add_mod _ _
  have hsw_val:(u3.getReg .x17).truncate 32=BitVec.ofNat 32 qk:=by
   rw [hu3_q,hqk_def];apply BVE;simp
  have hu3_A':NatRegs u3 .x10 .x11 .x12 acc':=hacc'_def ▸ hu3_A
  clear hqk_def hacc'_def
  set u4:=(u3.setWord32 (u3.getReg .x21+signExtend12 0#12) ((u3.getReg .x17).truncate 32)).setPC (u3.pc+4#64) with hu4_def
  have hu4_pc:u4.pc=HT 34:=by rw [hu4_def];change u3.pc+4#64=HT 34;rw [hu3_pc'];dc
  have hu4_reg:∀ r,u4.getReg r=u3.getReg r:=fun _ => rfl
  have st5:=symRun_safe_sound htCoefStep (CodeAt.sub codeAt_ht_tree 34 2 (by dc)) u4 hu4_pc trivial
  have hsub4:W64 (0x4000+4*(k+1))+18446744073709551612#64=W64 (0x4000+4*k) :=
   bv_sub4_step k
  have hu5_pc:(htCoefStep.res.toState u4).pc=HT 31:=by
   simp only [Result.toState,SPC,htCoefStep.res,E.eval,CmpOp.eval,BinOp.eval,
    hu4_reg,hu3_x21,(ru3 .x18 (by dc)).trans ((ru2 .x18 (by dc)).trans ((hu1_reg_ne .x18 (by dc)).trans hx18)),
    hsub4,bv_ult_eq,BVN (show 0x4000+4*k < 2 ^ 64 by om),
    show (0x4000#64:Word).toNat=0x4000 from rfl,
    decide_eq_false (show ¬(0x4000+4*k < 0x4000) by om)]
   dc
  have hu5_x21:(htCoefStep.res.toState u4).getReg .x21=W64 (0x4000+4*k):=by
   simp only [Result.toState,SGR,htCoefStep.res,RegFile.get,E.eval,BinOp.eval,
    hu4_reg,hu3_x21,hsub4]
  have ru5:RegsPreserved [.x21] u4 (htCoefStep.res.toState u4):=SymState.regsPreserved rfl u4 _
  have mu5:∀ a,(htCoefStep.res.toState u4).getMem a=u4.getMem a:=SymState.memEq_of_nil rfl u4 _
  generalize htCoefStep.res.toState u4=u5 at st5 hu5_pc hu5_x21 ru5 mu5
  have hsw_addr:u3.getReg .x21+signExtend12 0#12=W64 (0x4000+4*(k+1)):=by
   rw [hu3_x21];exact BVZ _
  have hws5:Words32At u5 0x4000 (ws.take (k+1) ++ (qk :: qs)):=by
   refine ⟨fun w hw => ?_,fun j hj => ?_⟩
   · rcases List.mem_append.mp hw with hw | hw
     · exact hwb w (List.mem_of_mem_take hw)
     · rcases List.mem_cons.mp hw with rfl | hw
       · exact hqk_lt
       · exact hws.1 w (by simp [hw])
   · have htk_len:(ws.take (k+1)).length=k+1:=by rw [List.length_take];om
     by_cases hjeq:j=k+1
     · subst hjeq
       have heq:(ws.take (k+1) ++ qk :: qs).getD (k+1) 0=qk:=by
        rw [List.getD_eq_getElem _ _ (by simp [htk_len]),List.getElem_append_right (by om)]
        simp only [htk_len,Nat.sub_self];rfl
       rw [heq]
       have:u5.getWord32 (W64 (0x4000+4*(k+1))) =
           (u3.setWord32 (W64 (0x4000+4*(k+1))) (BitVec.ofNat 32 qk)).getWord32
            (W64 (0x4000+4*(k+1))):=by
        unfold MachineState.getWord32;rw [mu5,hu4_def,MGM,hsw_addr,hsw_val]
       rw [this]
       exact setWord32_getWord32_self u3 (0x4000+4*(k+1)) qk (by om) (by om) hqk_lt
     · have hne:0x4000+4*(k+1) ≠ 0x4000+4*j:=by om
       have:u5.getWord32 (W64 (0x4000+4*j))=s.getWord32 (W64 (0x4000+4*j)):=by
        have h1:u5.getWord32 (W64 (0x4000+4*j)) =
            (u3.setWord32 (W64 (0x4000+4*(k+1))) (BitVec.ofNat 32 qk)).getWord32
             (W64 (0x4000+4*j)):=by
         unfold MachineState.getWord32;rw [mu5,hu4_def,MGM,hsw_addr,hsw_val]
        rw [h1,setWord32_getWord32_ne u3 _ _ _ (by om) (by om) (by om)
         (by simp [htk_len,hqlen] at hj;om) hne]
        unfold MachineState.getWord32;rw [mu3,mu2,hu1_mem]
       rw [this]
       have hprev:=hws.2 j (by simp [htk_len,hqlen,hlen] at hj ⊢;om)
       rw [hprev]
       by_cases hlt:j < k+1
       · rw [List.getD_eq_getElem _ _ (by simp [hlen];om),List.getElem_append_left (by simp [hlen];om),
          List.getElem_take,List.getD_eq_getElem _ _ (by simp [htk_len];om),
          List.getElem_append_left (by om),List.getElem_take]
       · rw [List.getD_eq_getElem _ _ (by simp [hlen,hqlen] at hj ⊢;om),
          List.getElem_append_right (by simp [hlen];om),
          List.getD_eq_getElem _ _ (by simp [htk_len,hqlen] at hj ⊢;om),
          List.getElem_append_right (by om)]
         have htk2:(ws.take (k+1+1)).length=k+2:=by rw [List.length_take];om
         have hsub:j - (k+1)=(j - (k+2))+1:=by om
         simp only [htk_len,htk2,hsub];rfl
  have hA5:NatRegs u5 .x10 .x11 .x12 acc' :=
   ⟨(ru5 .x10 (by dc)).trans ((hu4_reg .x10).trans hu3_A'.1),
    (ru5 .x11 (by dc)).trans ((hu4_reg .x11).trans hu3_A'.2.1),
    (ru5 .x12 (by dc)).trans ((hu4_reg .x12).trans hu3_A'.2.2)⟩
  have hm5_out:MemEqOutside [(0x4000,0x54c0)] s u5:=fun a ha => by
   have ha':a.toNat < 0x4000 \/ 0x54c0 ≤ a.toNat:=ha (0x4000,0x54c0) (by simp)
   rw [mu5,hu4_def,MGM,hsw_addr]
   unfold MachineState.setWord32
   rw [MachineState.getMem_setMem_ne (by intro h;have:=congrArg BitVec.toNat h;rw [alignToDword_toNat,BVN (by om)] at this;om),mu3,mu2,hu1_mem]
  have hr5_pres:RegsPreserved ([.x1,.x14,.x21] ++ s54Mm43Clob) s u5:=fun r hr =>
   (ru5 r (not_mem_sub (by dc) hr)).trans <| (hu4_reg r).trans <|
    (ru3 r (not_mem_sub (by dc) hr)).trans <| (ru2 r (not_mem_sub (by dc) hr)).trans <|
    hu1_reg_ne r (fun h => hr (by simp [h]))
  obtain ⟨t,st_rest,cy_rest,qs',hst_r,hcy_r,hsteps_r,ht_pc,hqs'_len,hws_t,hval_t,hAt,hrt,hmt⟩ :=
   ih (by om) u5 acc' (qk :: qs) hu5_pc hacc'_lt
    ((hr5_pres .x18 (by dc)).trans hx18) ((hr5_pres .x13 (by dc)).trans hx13)
    ((hr5_pres .x15 (by dc)).trans hx15) ((hr5_pres .x16 (by dc)).trans hx16)
    hu5_x21 hA5 (by simp [hqlen];om) hws5 hwb
  have htake_succ:wordValue32 (ws.take (k+2)) =
      wordValue32 (ws.take (k+1))+(2 ^ 32) ^ (k+1)*ws.getD (k+1) 0:=by
   have h1:ws.take (k+2)=ws.take (k+1) ++ [ws.getD (k+1) 0]:=by
    rw [List.take_add_one,List.getElem?_eq_getElem hlt_k,List.getD_eq_getElem _ _ hlt_k];rfl
   rw [h1,wordValue32_append,List.length_take,Nat.min_eq_left (by om),wordValue32,wordValue32]
   ring
  have hmod_eq:(acc'*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1))) % P_F =
      (acc*(2 ^ 32) ^ (k+2)+wordValue32 (ws.take (k+2))) % P_F:=by
   have htot:acc*(2 ^ 32) ^ (k+2)+wordValue32 (ws.take (k+2)) =
       acc'*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1)) +
       P_F*(qk*(2 ^ 32) ^ (k+1)):=by
    calc acc*(2 ^ 32) ^ (k+2)+wordValue32 (ws.take (k+2))
       =(acc*2 ^ 32+ws.getD (k+1) 0)*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1)):=by rw [htake_succ,pow_succ'];ring
     _=(qk*P_F+acc')*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1)):=by rw [← hdm]
     _=acc'*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1))+P_F*(qk*(2 ^ 32) ^ (k+1)):=by ring
   rw [htot,Nat.add_mul_mod_self_left]
  refine ⟨t,_,_,qs',by simp only [htCoefStep.res];om,by simp only [htCoefStep.res];om,
   (((((st1.trans st2).trans st3).trans st4).trans st5).trans hsteps_r),
   ht_pc,hqs'_len,hws_t,?_,?_,
   hr5_pres.trans hrt (fun _ h => h) (fun _ h => h),hm5_out.trans hmt⟩
  · rw [← hmod_eq]
    rw [wordValue32] at hval_t
    have htot:acc*(2 ^ 32) ^ (k+2)+wordValue32 (ws.take (k+2)) =
        acc'*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1)) +
        qk*P_F*(2 ^ 32) ^ (k+1):=by
     calc acc*(2 ^ 32) ^ (k+2)+wordValue32 (ws.take (k+2))
        =(acc*2 ^ 32+ws.getD (k+1) 0)*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1)):=by rw [htake_succ,pow_succ'];ring
      _=(qk*P_F+acc')*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1)):=by rw [← hdm]
      _=acc'*(2 ^ 32) ^ (k+1)+wordValue32 (ws.take (k+1))+qk*P_F*(2 ^ 32) ^ (k+1):=by ring
    have hp:(2 ^ 32:Nat) ^ (k+2)=2 ^ 32*(2 ^ 32) ^ (k+1):=pow_succ' _ _
    rw [htot,hp];linarith only [hval_t]
  · rwa [← hmod_eq]
private theorem s54_ht_coefs_loop (n:Nat) (hn_pos:n > 0) (hn:n ≤ 329) :
    ∀ (idx:Nat) (s:MachineState) (ws:List Nat),
     idx+n=329 -> s.pc=HT 23 ->
     s.getReg .x18=0x4000#64 -> s.getReg .x9=0x54c0#64 ->
     s.getReg .x19=W64 (0x6000+32*idx) ->
     s.getReg .x20=0x8920#64 ->
     ws.length=1328 -> Words32At s 0x4000 ws ->
     ∃ t steps cyc,steps ≤ 69100*n /\ cyc ≤ 106300*n /\
      SafeSteps s54KgImage s steps cyc t /\
      t.pc=HT 41 /\
      (∀ j < n,NatAt t (0x6000+32*(idx+j)) ((coefsOf n (wordValue32 ws)).getD j 0)) /\
      RegsPreserved ([.x1,.x13,.x14,.x15,.x16,.x19,.x21] ++ s54Mm43Clob) s t /\
      MemEqOutside [(0x4000,0x54c0),(0x6000+32*idx,0x6000+32*(idx+n))] s t:=by
 have hmb:=mem_bytes_val_ht;have hvl:=vm_lo_val_ht
 induction n with
 | zero =>
  intro idx s ws hsum hpc _ _ _ _ _ _
  exfalso;om
 | succ n ih =>
  intro idx s ws hsum hpc hx18 hx9 hx19 hx20 hlen hws
  have hpre:=symRun_safe_sound htCoefPre (CodeAt.sub codeAt_ht_tree 23 8 (by dc)) s hpc trivial
  have hu1_pc:(htCoefPre.res.toState s).pc=HT 31:=rfl
  have hu1_x21:(htCoefPre.res.toState s).getReg .x21=W64 (0x4000+4*1327):=by
   simp only [Result.toState,SGR,htCoefPre.res,RegFile.get,E.eval,BinOp.eval,hx9];dc
  have hu1_x13:(htCoefPre.res.toState s).getReg .x13=W64 (2 ^ 32):=by
   simp only [Result.toState,SGR,htCoefPre.res,RegFile.get,E.eval,BinOp.eval];dc
  have hu1_A:NatRegs (htCoefPre.res.toState s) .x10 .x11 .x12 0:=⟨rfl,rfl,rfl⟩
  have hu1_x15:(htCoefPre.res.toState s).getReg .x15=0#64:=rfl
  have hu1_x16:(htCoefPre.res.toState s).getReg .x16=0#64:=rfl
  have ru1:RegsPreserved [.x10,.x11,.x12,.x13,.x15,.x16,.x21] s (htCoefPre.res.toState s):=SymState.regsPreserved rfl s _
  have mu1:∀ a,(htCoefPre.res.toState s).getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  generalize htCoefPre.res.toState s=u1 at hpre hu1_pc hu1_x21 hu1_x13 hu1_A hu1_x15 hu1_x16 ru1 mu1
  have hws1:Words32At u1 0x4000 (ws.take 1328 ++ []):=by
   rw [List.take_of_length_le (by om),List.append_nil]
   exact ⟨hws.1,fun j hj => by unfold MachineState.getWord32;rw [mu1];exact hws.2 j hj⟩
  obtain ⟨u2,st_in,cy_in,ws',hst_in,hcy_in,hsteps_in,hu2_pc,hws'_len,hws2,hval2,hA2,ru2,mu2⟩ :=
   s54_ht_div_inner ws hlen 1327 (by om) u1 0 [] hu1_pc (by dc)
    ((ru1 .x18 (by dc)).trans hx18) hu1_x13 hu1_x15 hu1_x16 hu1_x21 hu1_A rfl hws1 hws.1
  rw [List.take_of_length_le (by om),Nat.zero_mul,Nat.zero_add] at hval2 hA2
  rw [wordValue32,Nat.zero_mul,Nat.zero_mul,Nat.add_zero] at hval2
  have hdiv_eq:wordValue32 ws'=wordValue32 ws / P_F:=by
   have hdm:=Nat.div_add_mod (wordValue32 ws) P_F
   have hpos:0 < P_F:=by dc
   have:wordValue32 ws'*P_F=(wordValue32 ws / P_F)*P_F:=by rw [Nat.mul_comm] at hdm;linarith only [hdm,hval2]
   exact Nat.eq_of_mul_eq_mul_right hpos this
  have hu2_x19:u2.getReg .x19=W64 (0x6000+32*idx) :=
   (ru2 .x19 (by dc)).trans ((ru1 .x19 (by dc)).trans hx19)
  have hu2_x20:u2.getReg .x20=0x8920#64 :=
   (ru2 .x20 (by dc)).trans ((ru1 .x20 (by dc)).trans hx20)
  have hpost:=symRun_safe_sound htCoefPost (CodeAt.sub codeAt_ht_tree 36 5 (by dc)) u2 hu2_pc (by
   simp only [Result.obligsSafe,htCoefPost.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hu2_x19]
   have h16:W64 (0x6000+32*idx)+16#64=W64 (0x6000+32*idx+16):=bv_ofNat_add_lit _ 16
   have h8  : W64 (0x6000+32*idx)+8#64 =W64 (0x6000+32*idx+8) :=bv_ofNat_add_lit _ 8
   rw [h16,h8,BVZ]
   exact ⟨ok_lo (by om) (by om),ok_lo (by om) (by om),ok_lo (by om) (by om)⟩)
  have hadd32:W64 (0x6000+32*idx)+32#64=W64 (0x6000+32*(idx+1)):=by
   rw [show (32#64:Word)=W64 32 from rfl,bv_ofNat_add,show 0x6000+32*idx+32=0x6000+32*(idx+1) by om]
  have hu3_pc:(htCoefPost.res.toState u2).pc=if n=0 then HT 41 else HT 23:=by
   simp only [Result.toState,SPC,htCoefPost.res,E.eval,CmpOp.eval,BinOp.eval,
    hu2_x19,hu2_x20,hadd32,bv_ult_eq]
   by_cases hn0:n=0
   · have hidx:idx+1=329:=by om
     rw [if_pos hn0,hidx];dc
   · have hlt:(W64 (0x6000+32*(idx+1))).toNat < (0x8920#64:Word).toNat:=by
      rw [BVN (by om)];have h8:(0x8920#64:Word).toNat=0x8920:=rfl;om
     rw [if_neg hn0,decide_eq_true hlt];dc
  have hu3_x19:(htCoefPost.res.toState u2).getReg .x19=W64 (0x6000+32*(idx+1)):=by
   simp only [Result.toState,SGR,htCoefPost.res,RegFile.get,E.eval,BinOp.eval,hu2_x19,hadd32]
  have h16:W64 (0x6000+32*idx)+16#64=W64 (0x6000+32*idx+16):=bv_ofNat_add_lit _ 16
  have h8  : W64 (0x6000+32*idx)+8#64 =W64 (0x6000+32*idx+8) :=bv_ofNat_add_lit _ 8
  have hu3_nat:NatAt (htCoefPost.res.toState u2) (0x6000+32*idx) (wordValue32 ws % P_F):=by
   refine ⟨Nat.mod_lt _ (by dc),?_,?_,?_⟩
   · simp only [Result.toState,SGM,htCoefPost.res,memEval_cons,memEval_nil,Addr.eval,E.eval,hu2_x19,h16,h8,BVZ]
     rw [if_neg (by intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om),BVN (by om)] at this;om),
      if_neg (by intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om),BVN (by om)] at this;om),
      if_true]
     exact hA2.1
   · simp only [Result.toState,SGM,htCoefPost.res,memEval_cons,memEval_nil,Addr.eval,E.eval,hu2_x19,h16,h8,BVZ]
     rw [if_neg (by intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om),BVN (by om)] at this;om),
      if_true]
     exact hA2.2.1
   · simp only [Result.toState,SGM,htCoefPost.res,memEval_cons,memEval_nil,Addr.eval,E.eval,hu2_x19,h16,h8,BVZ,if_true]
     exact hA2.2.2
  have hu3_mem:MemEqOutside [(0x6000+32*idx,0x6000+32*(idx+1))] u2 (htCoefPost.res.toState u2):=fun a ha => by
   have ha':a.toNat < 0x6000+32*idx \/ 0x6000+32*(idx+1) ≤ a.toNat :=
    ha (0x6000+32*idx,0x6000+32*(idx+1)) (by simp)
   simp only [Result.toState,SGM,htCoefPost.res,memEval_cons,memEval_nil,Addr.eval,E.eval,hu2_x19,h16,h8,BVZ]
   rw [if_neg (by intro h;rw [h,BVN (by om)] at ha';om),
    if_neg (by intro h;rw [h,BVN (by om)] at ha';om),
    if_neg (by intro h;rw [h,BVN (by om)] at ha';om)]
  have ru3:RegsPreserved [.x19] u2 (htCoefPost.res.toState u2):=SymState.regsPreserved rfl u2 _
  generalize htCoefPost.res.toState u2=u3 at hpost hu3_pc hu3_x19 hu3_nat hu3_mem ru3
  have hr3:RegsPreserved ([.x1,.x13,.x14,.x15,.x16,.x19,.x21] ++ s54Mm43Clob) s u3:=fun r hr =>
   (ru3 r (not_mem_sub (by dc) hr)).trans <|
    (ru2 r (not_mem_sub (by dc) hr)).trans <| ru1 r (not_mem_sub (by dc) hr)
  have hm3:MemEqOutside [(0x4000,0x54c0),(0x6000+32*idx,0x6000+32*(idx+1))] s u3:=fun a ha => by
   have h1:a.toNat < 0x4000 \/ 0x54c0 ≤ a.toNat:=ha (0x4000,0x54c0) (by simp)
   have h2:a.toNat < 0x6000+32*idx \/ 0x6000+32*(idx+1) ≤ a.toNat :=
    ha (0x6000+32*idx,0x6000+32*(idx+1)) (by simp)
   rw [hu3_mem a (by intro r hr;simp at hr;subst hr;exact h2),
    mu2 a (by intro r hr;simp at hr;subst hr;exact h1),mu1 a]
  cases n with
  | zero =>
   rw [if_pos rfl] at hu3_pc
   refine ⟨u3,_,_,by simp only [htCoefPre.res,htCoefPost.res];om,by simp only [htCoefPre.res,htCoefPost.res];om,(hpre.trans hsteps_in).trans hpost,hu3_pc,?_,hr3,hm3⟩
   intro j hj
   obtain rfl:j=0:=by om
   simpa [coefsOf] using hu3_nat
  | succ m =>
   rw [if_neg (by om)] at hu3_pc
   have hws3:Words32At u3 0x4000 ws':=⟨hws2.1,fun j hj => by
    unfold MachineState.getWord32
    rw [hu3_mem _ (by intro r hr;simp at hr;subst hr;left;rw [alignToDword_toNat,BVN (by om)];om)]
    exact hws2.2 j hj⟩
   obtain ⟨t,st_r,cy_r,hst_r,hcy_r,hsteps_r,ht_pc,hnat_r,hr_r,hm_r⟩ :=
    ih (by om) (by om) (idx+1) u3 ws' (by om) hu3_pc
     ((hr3 .x18 (by dc)).trans hx18) ((hr3 .x9 (by dc)).trans hx9)
     hu3_x19 ((hr3 .x20 (by dc)).trans hx20) hws'_len hws3
   refine ⟨t,_,_,by simp only [htCoefPre.res,htCoefPost.res];om,by simp only [htCoefPre.res,htCoefPost.res];om,((hpre.trans hsteps_in).trans hpost).trans hsteps_r,ht_pc,?_,
    hr3.trans hr_r (fun _ h => h) (fun _ h => h),?_⟩
   · intro j hj
     cases j with
     | zero =>
      simp only [coefsOf,Nat.add_zero,List.getD_cons_zero]
      refine hu3_nat.of_memEq (fun k hk => hm_r _ (by
       intro r hr;rcases (by simpa using hr:r=(0x4000,0x54c0) \/ r=(0x6000+32*(idx+1),0x6000+32*(idx+1+(m+1)))) with rfl | rfl
       · right;rw [BVN (by om)];om
       · left;rw [BVN (by om)];om))
     | succ j' =>
      have h1:=hnat_r j' (by om)
      rw [hdiv_eq] at h1
      have ha:0x6000+32*(idx+(j'+1))=0x6000+32*(idx+1+j'):=by om
      rw [ha];simpa [coefsOf] using h1
   · intro a ha
     have ha1:a.toNat < 0x4000 \/ 0x54c0 ≤ a.toNat:=ha (0x4000,0x54c0) (by simp)
     have ha2:a.toNat < 0x6000+32*idx \/ 0x6000+32*(idx+(m+2)) ≤ a.toNat :=
      ha (0x6000+32*idx,0x6000+32*(idx+(m+2))) (by simp)
     rw [hm_r a (by intro r hr;rcases (by simpa using hr:r=(0x4000,0x54c0) \/ r=(0x6000+32*(idx+1),0x6000+32*(idx+1+(m+1)))) with rfl | rfl;exact ha1;om),
      hm3 a (by intro r hr;rcases (by simpa using hr:r=(0x4000,0x54c0) \/ r=(0x6000+32*idx,0x6000+32*(idx+1))) with rfl | rfl;exact ha1;om)]
theorem s54_ht_coefs_safe (s:MachineState) (ws:List Nat)
    (hpc:s.pc=HT 20) (hx2:s.getReg .x2=0xfffd30#64) (hx3:s.getReg .x3=0x1000#64)
    (hx18:s.getReg .x18=0x4000#64) (hx9:s.getReg .x9=0x54c0#64)
    (hlen:ws.length=1328) (hws:Words32At s 0x4000 ws) :
    ∃ t steps cyc,steps ≤ 22800000 /\ cyc ≤ 35000000 /\
     SafeSteps s54KgImage s steps cyc t /\
     t.pc=HT 41 /\ t.getReg .x2=0xfffd30#64 /\ t.getReg .x3=0x1000#64 /\
     (∀ i < 329,NatAt t (0x6000+32*i) ((coefsOf 329 (wordValue32 ws)).getD i 0)) /\
     MemEqOutside [(0x4000,0x54c0),(0x6000,0x8920)] s t:=by
 have hinit:=symRun_safe_sound htCoefInit (CodeAt.sub codeAt_ht_tree 20 3 (by dc)) s hpc trivial
 have hu0_pc:(htCoefInit.res.toState s).pc=HT 23:=rfl
 have hu0_x19:(htCoefInit.res.toState s).getReg .x19=W64 (0x6000+32*0):=rfl
 have hu0_x20:(htCoefInit.res.toState s).getReg .x20=0x8920#64:=rfl
 have ru0:RegsPreserved [.x19,.x20] s (htCoefInit.res.toState s):=SymState.regsPreserved rfl s _
 have mu0:∀ a,(htCoefInit.res.toState s).getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 generalize htCoefInit.res.toState s=u0 at hinit hu0_pc hu0_x19 hu0_x20 ru0 mu0
 have hws0:Words32At u0 0x4000 ws:=⟨hws.1,fun j hj => by unfold MachineState.getWord32;rw [mu0];exact hws.2 j hj⟩
 obtain ⟨t,st,cy,hst,hcy,hsteps,ht_pc,hnat,hrt,hmt⟩ :=
  s54_ht_coefs_loop 329 (by dc) le_rfl 0 u0 ws rfl hu0_pc
   ((ru0 .x18 (by dc)).trans hx18) ((ru0 .x9 (by dc)).trans hx9) hu0_x19 hu0_x20 hlen hws0
 refine ⟨t,_,_,by simp only [htCoefInit.res];om,by simp only [htCoefInit.res];om,hinit.trans hsteps,ht_pc,
  (hrt .x2 (by dc)).trans ((ru0 .x2 (by dc)).trans hx2),
  (hrt .x3 (by dc)).trans ((ru0 .x3 (by dc)).trans hx3),
  fun i hi => by simpa using hnat i hi,
  fun a ha => (hmt a ha).trans (mu0 a)⟩
private theorem reverseIndex_lt:∀ k n,reverseIndex k n < 2 ^ k
 | 0,_ => by simp [reverseIndex]
 | k+1,n => by
  rw [reverseIndex,pow_succ']
  have:=reverseIndex_lt k (n / 2)
  have hm:n % 2=0 \/ n % 2=1:=by om
  rcases hm with hm | hm <;> rw [hm] <;> om
private theorem reverseIndex_9_invol:∀ n < 512,reverseIndex 9 (reverseIndex 9 n)=n:=by dc
private theorem htRoot3_lt_2_128:htRoot 3 < 2 ^ 128:=by dc
private theorem htRoot3_lt_P:htRoot 3 < P_F:=by dc
private theorem htRoot3_pow512:(htRoot 3:ZMod P) ^ 512=1:=by
 have h:=root_order 3
 change orderOf (htRoot 3:ZMod P)=512 at h
 rw [← h];exact pow_orderOf_eq_one _
private theorem htRoot3_pow256:(htRoot 3:ZMod P) ^ 256=-1:=by
 have h512:=htRoot3_pow512
 have hsq:((htRoot 3:ZMod P) ^ 256) ^ 2=1:=by rw [← pow_mul];exact h512
 have hne:(htRoot 3:ZMod P) ^ 256 ≠ 1:=by
  intro h1
  have hord:=root_order 3
  change orderOf (htRoot 3:ZMod P)=512 at hord
  have hdvd:512 ∣ 256:=hord ▸ orderOf_dvd_of_pow_eq_one h1
  om
 rcases sq_eq_one_iff.mp hsq with h1 | hm1
 · exact absurd h1 hne
 · exact hm1
private theorem zmod_sub_eq_mod {a b:Nat} (_ha:a < P_F) (hb:b < P_F) :
    (((a+P_F - b) % P_F:Nat):ZMod P)=(a:ZMod P) - (b:ZMod P):=by
 have h1:(((a+P_F - b) % P_F:Nat):ZMod P)=((a+P_F - b:Nat):ZMod P):=by
  exact ZMod.natCast_mod _ P
 rw [h1]
 have h2:a+P_F - b+b=a+P_F:=by om
 have h3:=congrArg (Nat.cast (R:=ZMod P)) h2
 simp only [Nat.cast_add,show (P_F:ZMod P)=0 from ZMod.natCast_self P,add_zero] at h3
 exact eq_sub_of_add_eq h3
private theorem zmod_mul_eq_mod (a b:Nat) :
    (((a*b) % P_F:Nat):ZMod P)=(a:ZMod P)*(b:ZMod P):=by
 rw [show (((a*b) % P_F:Nat):ZMod P)=((a*b:Nat):ZMod P) from ZMod.natCast_mod _ P,Nat.cast_mul]
private theorem zmod_add_eq_mod (a b:Nat) :
    (((a+b) % P_F:Nat):ZMod P)=(a:ZMod P)+(b:ZMod P):=by
 rw [show (((a+b) % P_F:Nat):ZMod P)=((a+b:Nat):ZMod P) from ZMod.natCast_mod _ P,Nat.cast_add]
private theorem polyAt_lt (x:Nat) (cs:List Nat):polyAt x cs < P_F:=by
 cases cs with
 | nil => exact (by decide:0 < P_F)
 | cons c cs => exact Nat.mod_lt _ (by decide:0 < P_F)
private theorem polyAt_cast (x:Nat) (cs:List Nat) :
    (polyAt x cs:ZMod P)=∑ k ∈ Finset.range cs.length,(cs.getD k 0:ZMod P)*(x:ZMod P) ^ k:=by
 induction cs with
 | nil => simp [polyAt]
 | cons c cs ih =>
  simp only [polyAt,List.length_cons]
  rw [show (((c+x*polyAt x cs) % P_F:Nat):ZMod P)=((c+x*polyAt x cs:Nat):ZMod P) from ZMod.natCast_mod _ P,
   Nat.cast_add,Nat.cast_mul,ih,Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ'];ring
private theorem dit_eq_polyAt (co:List Nat) (hlen:co.length=329) (c j:Nat) (hj:j < 512) :
    let a:Nat -> ZMod P:=fun k => if k < 329 then (co.getD k 0:ZMod P)*((2:ZMod P) ^ c) ^ k else 0
    (dit 9 (htRoot 3:ZMod P) a j).val=polyAt (2 ^ c*htRoot 3 ^ j % P_F) co:=by
 intro a
 have hdit:=dit_eq_transform 9 (htRoot 3:ZMod P) (by dc) htRoot3_pow512 htRoot3_pow256 a ⟨j,hj⟩
 have hcast:(polyAt (2 ^ c*htRoot 3 ^ j % P_F) co:ZMod P)=dit 9 (htRoot 3:ZMod P) a j:=by
  rw [polyAt_cast,hlen,hdit]
  rw [Fin.sum_univ_eq_sum_range (f:=fun k => (htRoot 3:ZMod P) ^ (j*k)*a k)]
  have hsplit : ∑ k ∈ Finset.range 512,(htRoot 3:ZMod P) ^ (j*k)*a k =
      ∑ k ∈ Finset.range 329,(htRoot 3:ZMod P) ^ (j*k)*a k:=by
   have hsub:Finset.range 329 ⊆ Finset.range 512:=Finset.range_mono (by dc)
   rw [← Finset.sum_subset hsub]
   intro k _ hk
   simp only [Finset.mem_range,not_lt] at hk
   simp [a,Nat.not_lt.mpr hk]
  rw [show (2 ^ 9:Nat)=512 from rfl,hsplit]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk':k < 329:=Finset.mem_range.mp hk
  simp only [a,hk',↓reduceIte]
  have hpt:((2 ^ c*htRoot 3 ^ j % P_F:Nat):ZMod P)=(2:ZMod P) ^ c*(htRoot 3:ZMod P) ^ j:=by
   rw [show (((2 ^ c*htRoot 3 ^ j % P_F:Nat):ZMod P))=((2 ^ c*htRoot 3 ^ j:Nat):ZMod P) from ZMod.natCast_mod _ P]
   push_cast;rfl
  rw [hpt,mul_pow,← pow_mul]
  ring
 rw [← hcast,ZMod.val_natCast,NML (show polyAt _ _ < P from polyAt_lt _ _)]
shrincs_block hInit    :=rawRun {} ((CODE_ht_tree.drop 41).take 7) (HT 41) 10
shrincs_block hCoset   :=rawRun {} ((CODE_ht_tree.drop 48).take 6) (HT 48) 10
shrincs_block hPtInit  :=rawRun {} ((CODE_ht_tree.drop 54).take 4) (HT 54) 8
shrincs_block hLoopA   :=rawRun {} ((CODE_ht_tree.drop 58).take 3) (HT 58) 6
shrincs_block hLoopB   :=rawRun {} ((CODE_ht_tree.drop 62).take 4) (HT 62) 8
shrincs_block hLoopCmp :=rawRun {} ((CODE_ht_tree.drop 67).take 1) (HT 67) 4
shrincs_block hStore   :=rawRun {} ((CODE_ht_tree.drop 68).take 5) (HT 68) 8
shrincs_block hStepA   :=rawRun {} ((CODE_ht_tree.drop 73).take 6) (HT 73) 10
shrincs_block hStepB1  :=rawRun {} ((CODE_ht_tree.drop 80).take 5) (HT 80) 8
shrincs_block hStepB2  :=rawRun {} ((CODE_ht_tree.drop 85).take 1) (HT 85) 4
private theorem h_bv_sub32 (i:Nat) :
    W64 (0x6000+32*(i+1))+18446744073709551584#64=W64 (0x6000+32*i):=by
 have h1:W64 (0x6000+32*(i+1))=W64 (0x6000+32*i)+32#64:=by
  rw [show 0x6000+32*(i+1)=(0x6000+32*i)+32 by om,← bv_ofNat_add]
 rw [h1,BitVec.add_assoc,show (32#64:Word)+18446744073709551584#64=0#64 from rfl,BVZ]
private theorem h_bv_sub24 (i:Nat) :
    W64 (0x6000+32*(i+1))+18446744073709551592#64=W64 (0x6000+32*i+8):=by
 have h1:W64 (0x6000+32*(i+1))=W64 (0x6000+32*i+8)+24#64:=by
  rw [show 0x6000+32*(i+1)=(0x6000+32*i+8)+24 by om,← bv_ofNat_add]
 rw [h1,BitVec.add_assoc,show (24#64:Word)+18446744073709551592#64=0#64 from rfl,BVZ]
private theorem h_bv_sub16 (i:Nat) :
    W64 (0x6000+32*(i+1))+18446744073709551600#64=W64 (0x6000+32*i+16):=by
 have h1:W64 (0x6000+32*(i+1))=W64 (0x6000+32*i+16)+16#64:=by
  rw [show 0x6000+32*(i+1)=(0x6000+32*i+16)+16 by om,← bv_ofNat_add]
 rw [h1,BitVec.add_assoc,show (16#64:Word)+18446744073709551600#64=0#64 from rfl,BVZ]
private theorem h_bv_sub1 (n:Nat) :
    W64 (n+1)+18446744073709551615#64=W64 n:=by
 rw [← bv_ofNat_add,BitVec.add_assoc,show (1#64:Word)+18446744073709551615#64=0#64 from rfl,BVZ]
private theorem h_bv_add24 (idx:Nat) :
    W64 (0x10000+24*idx)+24#64=W64 (0x10000+24*(idx+1)):=by
 rw [bv_add24,show 0x10000+24*idx+24=0x10000+24*(idx+1) by om]
private theorem bv_shl_two_pow (c:Nat) (hc:c < 18) :
    (1#64:Word) <<< ((W64 c).toNat % 64)=W64 (2 ^ c):=by
 apply BVE
 have hlt:2 ^ c < 2 ^ 18:=Nat.pow_lt_pow_right (by dc) hc
 rw [BitVec.toNat_shiftLeft,BVN (show c < 2 ^ 64 by om),NML (show c < 64 by om),
  show (1#64:Word).toNat=1 from rfl,Nat.shiftLeft_eq,Nat.one_mul,BVN (by om),NML (by om)]
private theorem polyAt_drop_step (x:Nat) (co:List Nat) (i:Nat) (hi:i < co.length) :
    ((polyAt x (co.drop (i+1))*x) % P_F+co.getD i 0) % P_F=polyAt x (co.drop i):=by
 have hd:co.drop i=co.getD i 0 :: co.drop (i+1):=by
  rw [List.drop_eq_getElem_cons hi,List.getD_eq_getElem _ _ hi]
 rw [hd,polyAt,Nat.mod_add_mod,Nat.add_comm,Nat.mul_comm]
private theorem pt_mul_root (c j:Nat) :
    (2 ^ c*htRoot 3 ^ j % P_F*htRoot 3) % P_F=2 ^ c*htRoot 3 ^ (j+1) % P_F:=by
 rw [Nat.mod_mul_mod,Nat.mul_assoc,← pow_succ]
private theorem horner_inner (co:List Nat) (hlen:co.length=329) (x:Nat) (hx:x < P_F) :
    ∀ k:Nat,k ≤ 329 -> 0 < k -> ∀ s:MachineState,
     s.pc=HT 58 -> s.getReg .x2=0xfffd30#64 -> s.getReg .x18=0x6000#64 ->
     s.getReg .x21=W64 (0x6000+32*k) ->
     NatRegs s .x10 .x11 .x12 (polyAt x (co.drop k)) ->
     NatRegs s .x23 .x24 .x25 x ->
     (∀ i < 329,NatAt s (0x6000+32*i) (co.getD i 0)) ->
     ∃ t st cy,st ≤ 349*k /\ cy ≤ 517*k /\ SafeSteps s54KgImage s st cy t /\
      t.pc=HT 68 /\
      NatRegs t .x10 .x11 .x12 (polyAt x co) /\
      RegsPreserved (.x1 :: .x21 :: (s54Mm129Clob ++ s54AmClob)) s t /\
      MemEqOutside [(0xfffd00,0xfffd30)] s t:=by
 intro k
 induction k with
 | zero => intro _ hpos;om
 | succ k' ih =>
  intro hle _ s hpc hx2 hx18 hx21 hacc hxR hco
  have hk_lt:k' < 329:=by om
  have hLA:=symRun_safe_sound hLoopA (CodeAt.sub codeAt_ht_tree 58 3 (by decide +kernel)) s hpc trivial
  have hu1_pc:(hLoopA.res.toState s).pc=HT 61:=rfl
  have hu1_B:NatRegs (hLoopA.res.toState s) .x14 .x15 .x16 x:=
   ⟨by simp only [Result.toState,SGR,hLoopA.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hxR.1,
    by simp only [Result.toState,SGR,hLoopA.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hxR.2.1,
    by simp only [Result.toState,SGR,hLoopA.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hxR.2.2⟩
  have ru1:RegsPreserved [.x14,.x15,.x16] s (hLoopA.res.toState s):=SymState.regsPreserved rfl s _
  have mu1:∀ a,(hLoopA.res.toState s).getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  generalize hLoopA.res.toState s=u1 at hLA hu1_pc hu1_B ru1 mu1
  obtain ⟨u2,hc1,hu2_pc,_,hu2_ra,ru2,mu2⟩:=s54_call_safe (CodeAt.sub codeAt_ht_tree 61 1 (by decide +kernel))
   (tgt:=S54_PC_mulmod129) (off:=BitVec.ofInt 21 (-668)) rfl (by dc) u1 hu1_pc
  have hu2_x2:u2.getReg .x2=0xfffd30#64:=(ru2 .x2 (by dc)).trans ((ru1 .x2 (by dc)).trans hx2)
  obtain ⟨u3,km,cym,hkm,hcym,hmul,hu3_pc,hu3_A,ru3,mu3⟩:=s54_mulmod129_safe u2 hu2_pc 0xfffd30 _ _ hu2_x2
   (by dc) (by dc) (by dc) (polyAt_lt x _) hx
   ⟨(ru2 .x10 (by dc)).trans ((ru1 .x10 (by dc)).trans hacc.1),
    (ru2 .x11 (by dc)).trans ((ru1 .x11 (by dc)).trans hacc.2.1),
    (ru2 .x12 (by dc)).trans ((ru1 .x12 (by dc)).trans hacc.2.2)⟩
   ⟨(ru2 .x14 (by dc)).trans hu1_B.1,(ru2 .x15 (by dc)).trans hu1_B.2.1,(ru2 .x16 (by dc)).trans hu1_B.2.2⟩
  have hu3_pc':u3.pc=HT 62:=by rw [hu3_pc,hu2_ra];dc
  have hu3_x21:u3.getReg .x21=W64 (0x6000+32*(k'+1)):=
   (ru3 .x21 (by dc)).trans ((ru2 .x21 (by dc)).trans ((ru1 .x21 (by dc)).trans hx21))
  have hco_k:NatAt u3 (0x6000+32*k') (co.getD k' 0):=
   (hco k' hk_lt).of_memEq fun m hm =>
    (mu3 _ (by intro r hr;rcases (by simpa using hr:r=(0xfffd00,0xfffd30)) with rfl;rw [BVN (by om)];om)).trans <|
    (mu2 _).trans (mu1 _)
  have hLB:=symRun_safe_sound hLoopB (CodeAt.sub codeAt_ht_tree 62 4 (by decide +kernel)) u3 hu3_pc' (by
   simp only [Result.obligsSafe,hLoopB.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
    hu3_x21,h_bv_sub32,h_bv_sub24,h_bv_sub16,bv_add8,bv_add16,BVZ]
   exact ⟨ok_lo (by om) (by unfold VM_LO;om),ok_lo (by om) (by unfold VM_LO;om),ok_lo (by om) (by unfold VM_LO;om)⟩)
  have hu4_pc:(hLoopB.res.toState u3).pc=HT 66:=rfl
  have hu4_x21:(hLoopB.res.toState u3).getReg .x21=W64 (0x6000+32*k'):=by
   simp only [Result.toState,SGR,hLoopB.res,RegFile.get,E.eval,BinOp.eval,hu3_x21,h_bv_sub32]
  have hu4_B:NatRegs (hLoopB.res.toState u3) .x14 .x15 .x16 (co.getD k' 0):=
   ⟨by simp only [Result.toState,SGR,hLoopB.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,hu3_x21,h_bv_sub32,BVZ];exact hco_k.2.1,
    by simp only [Result.toState,SGR,hLoopB.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,hu3_x21,h_bv_sub32,h_bv_sub24,bv_add8];exact hco_k.2.2.1,
    by simp only [Result.toState,SGR,hLoopB.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,hu3_x21,h_bv_sub32,h_bv_sub16,bv_add16];exact hco_k.2.2.2⟩
  have ru4:RegsPreserved [.x14,.x15,.x16,.x21] u3 (hLoopB.res.toState u3):=SymState.regsPreserved rfl u3 _
  have mu4:∀ a,(hLoopB.res.toState u3).getMem a=u3.getMem a:=SymState.memEq_of_nil rfl u3 _
  generalize hLoopB.res.toState u3=u4 at hLB hu4_pc hu4_x21 hu4_B ru4 mu4
  obtain ⟨u5,hc2,hu5_pc,_,hu5_ra,ru5,mu5⟩:=s54_call_safe (CodeAt.sub codeAt_ht_tree 66 1 (by decide +kernel))
   (tgt:=S54_PC_addmod129) (off:=BitVec.ofInt 21 (-480)) rfl (by dc) u4 hu4_pc
  obtain ⟨u6,ka,cya,hka,hcya,hadd,hu6_pc,hu6_A,ru6,mu6⟩:=s54_addmod129_safe u5 hu5_pc _ _
   (Nat.mod_lt _ (by dc)) hco_k.1
   ⟨(ru5 .x10 (by dc)).trans ((ru4 .x10 (by dc)).trans hu3_A.1),
    (ru5 .x11 (by dc)).trans ((ru4 .x11 (by dc)).trans hu3_A.2.1),
    (ru5 .x12 (by dc)).trans ((ru4 .x12 (by dc)).trans hu3_A.2.2)⟩
   ⟨(ru5 .x14 (by dc)).trans hu4_B.1,(ru5 .x15 (by dc)).trans hu4_B.2.1,(ru5 .x16 (by dc)).trans hu4_B.2.2⟩
  have hu6_pc':u6.pc=HT 67:=by rw [hu6_pc,hu5_ra];dc
  rw [polyAt_drop_step x co k' (by om)] at hu6_A
  have hu6_x18:u6.getReg .x18=0x6000#64:=
   (ru6 .x18 (by dc)).trans ((ru5 .x18 (by dc)).trans ((ru4 .x18 (by dc)).trans
    ((ru3 .x18 (by dc)).trans ((ru2 .x18 (by dc)).trans ((ru1 .x18 (by dc)).trans hx18)))))
  have hu6_x21:u6.getReg .x21=W64 (0x6000+32*k'):=
   (ru6 .x21 (by dc)).trans ((ru5 .x21 (by dc)).trans hu4_x21)
  have hLC:=symRun_safe_sound hLoopCmp (CodeAt.sub codeAt_ht_tree 67 1 (by decide +kernel)) u6 hu6_pc' trivial
  have ru7:RegsPreserved [] u6 (hLoopCmp.res.toState u6):=SymState.regsPreserved rfl u6 _
  have mu7:∀ a,(hLoopCmp.res.toState u6).getMem a=u6.getMem a:=SymState.memEq_of_nil rfl u6 _
  have hstep1:SafeSteps s54KgImage s (hLoopA.res.steps+1+km+hLoopB.res.steps+1+ka+hLoopCmp.res.steps)
      (hLoopA.res.cycles+1+cym+hLoopB.res.cycles+1+cya+hLoopCmp.res.cycles) (hLoopCmp.res.toState u6):=
   (((((hLA.trans hc1).trans hmul).trans hLB).trans hc2).trans hadd).trans hLC
  have hreg1:RegsPreserved (.x1 :: .x21 :: (s54Mm129Clob ++ s54AmClob)) s (hLoopCmp.res.toState u6):=fun r hr =>
   (ru7 r (by simp)).trans <| (ru6 r (by simp [s54AmClob] at hr ⊢;tauto)).trans <|
   (ru5 r (by simp at hr ⊢;exact hr.1)).trans <| (ru4 r (by simp [s54Mm129Clob] at hr ⊢;tauto)).trans <|
   (ru3 r (by simp [s54Mm129Clob] at hr ⊢;tauto)).trans <| (ru2 r (by simp at hr ⊢;exact hr.1)).trans <|
   (ru1 r (by simp [s54Mm129Clob] at hr ⊢;tauto))
  have hmem1:MemEqOutside [(0xfffd00,0xfffd30)] s (hLoopCmp.res.toState u6):=fun a ha =>
   (mu7 a).trans <| (mu6 a).trans <| (mu5 a).trans <| (mu4 a).trans <| (mu3 a ha).trans <| (mu2 a).trans (mu1 a)
  by_cases hk0:k'=0
  · subst hk0
    have hpc7:(hLoopCmp.res.toState u6).pc=HT 68:=by
     simp only [Result.toState,SPC,hLoopCmp.res,E.eval,CmpOp.eval,hu6_x18,hu6_x21];dc
    refine ⟨hLoopCmp.res.toState u6,_,_,by simp only [hLoopA.res,hLoopB.res,hLoopCmp.res];om,
     by simp only [hLoopA.res,hLoopB.res,hLoopCmp.res];om,hstep1,hpc7,
     ⟨(ru7 .x10 (by dc)).trans hu6_A.1,(ru7 .x11 (by dc)).trans hu6_A.2.1,(ru7 .x12 (by dc)).trans hu6_A.2.2⟩,
     hreg1,hmem1⟩
  · have hkpos:0 < k':=Nat.pos_of_ne_zero hk0
    have hpc7:(hLoopCmp.res.toState u6).pc=HT 58:=by
     simp only [Result.toState,SPC,hLoopCmp.res,E.eval,CmpOp.eval,hu6_x18,hu6_x21]
     rw [if_pos (by rw [BitVec.ult,decide_eq_true_eq,BVN (show 0x6000+32*k' < 2 ^ 64 by om)];show 0x6000 < 0x6000+32*k';om)]
     rfl
    generalize hLoopCmp.res.toState u6=u7 at hstep1 hreg1 hmem1 hpc7 ru7
    obtain ⟨t,str,cyr,hstr,hcyr,hrest,ht_pc,ht_A,hregr,hmemr⟩:=ih (by om) hkpos u7 hpc7
     ((hreg1 .x2 (by dc)).trans hx2) ((hreg1 .x18 (by dc)).trans hx18)
     ((ru7 .x21 (by dc)).trans hu6_x21)
     ⟨(ru7 .x10 (by dc)).trans hu6_A.1,(ru7 .x11 (by dc)).trans hu6_A.2.1,(ru7 .x12 (by dc)).trans hu6_A.2.2⟩
     ⟨(hreg1 .x23 (by dc)).trans hxR.1,(hreg1 .x24 (by dc)).trans hxR.2.1,(hreg1 .x25 (by dc)).trans hxR.2.2⟩
     (fun i hi => (hco i hi).of_memEq fun m hm =>
      hmem1 _ (by intro r hr;rcases (by simpa using hr:r=(0xfffd00,0xfffd30)) with rfl;rw [BVN (by om)];om))
    exact ⟨t,_,_,by simp only [hLoopA.res,hLoopB.res,hLoopCmp.res];om,
     by simp only [hLoopA.res,hLoopB.res,hLoopCmp.res];om,
     hstep1.trans hrest,ht_pc,ht_A,hreg1.trans hregr (fun _ h => h) (fun _ h => h),
     fun a ha => (hmemr a ha).trans (hmem1 a ha)⟩
private theorem horner_points (co:List Nat) (hlen:co.length=329) :
    ∀ rem idx:Nat,idx+rem=9064 -> 0 < rem -> ∀ s:MachineState,
     s.pc=HT 54 -> s.getReg .x2=0xfffd30#64 -> s.getReg .x3=0x1000#64 ->
     s.getReg .x8=W64 (idx / 512+1) -> s.getReg .x9=0x451c0#64 ->
     s.getReg .x18=0x6000#64 -> s.getReg .x19=0x8920#64 ->
     s.getReg .x20=W64 (0x10000+24*idx) -> s.getReg .x22=W64 (512 - idx % 512) ->
     NatRegs s .x23 .x24 .x25 (2 ^ (idx / 512)*htRoot 3 ^ (idx % 512) % P_F) ->
     s.getMem 0xfffff0#64=W64 (htRoot 3 % 2 ^ 64) ->
     s.getMem 0xfffff8#64=W64 (htRoot 3 / 2 ^ 64) ->
     (∀ i < 329,NatAt s (0x6000+32*i) (co.getD i 0)) ->
     ∃ t st cy,st ≤ 115200*rem /\ cy ≤ 170600*rem /\ SafeSteps s54KgImage s st cy t /\
      t.pc=HT 194 /\ t.getReg .x2=0xfffd30#64 /\ t.getReg .x3=0x1000#64 /\
      (∀ k,idx ≤ k -> k < 9064 -> NatAt t (0x10000+24*k) (polyAt (2 ^ (k / 512)*htRoot 3 ^ (k % 512) % P_F) co)) /\
      MemEqOutside [(0x10000+24*idx,0x451c0),(0xfffd00,0xfffd30)] s t:=by
 intro rem
 induction rem with
 | zero => intro _ _ hpos;om
 | succ rem' ih =>
  intro idx hsum _ s hpc hx2 hx3 hx8 hx9 hx18 hx19 hx20 hx22 hxR hr0 hr1 hco
  have hidx_lt:idx < 9064:=by om
  have hc_lt:idx / 512 < 18:=by om
  have hj_lt:idx % 512 < 512:=Nat.mod_lt _ (by dc)
  have hPI:=symRun_safe_sound hPtInit (CodeAt.sub codeAt_ht_tree 54 4 (by decide +kernel)) s hpc trivial
  have hu1_pc:(hPtInit.res.toState s).pc=HT 58:=rfl
  have hu1_x21:(hPtInit.res.toState s).getReg .x21=W64 (0x6000+32*329):=by
   simp only [Result.toState,SGR,hPtInit.res,RegFile.get,E.eval,BinOp.eval,hx19,BVZ]
  have hu1_acc:NatRegs (hPtInit.res.toState s) .x10 .x11 .x12 (polyAt (2 ^ (idx / 512)*htRoot 3 ^ (idx % 512) % P_F) (co.drop 329)):=by
   rw [List.drop_of_length_le (by om),polyAt]
   exact ⟨rfl,rfl,rfl⟩
  have ru1:RegsPreserved [.x10,.x11,.x12,.x21] s (hPtInit.res.toState s):=SymState.regsPreserved rfl s _
  have mu1:∀ a,(hPtInit.res.toState s).getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  generalize hPtInit.res.toState s=u1 at hPI hu1_pc hu1_x21 hu1_acc ru1 mu1
  obtain ⟨u2,sti,cyi,hsti,hcyi,hinn,hu2_pc,hu2_A,ru2,mu2⟩:=horner_inner co hlen
   (2 ^ (idx / 512)*htRoot 3 ^ (idx % 512) % P_F) (Nat.mod_lt _ (by dc)) 329 le_rfl (by dc) u1
   hu1_pc ((ru1 .x2 (by dc)).trans hx2) ((ru1 .x18 (by dc)).trans hx18) hu1_x21 hu1_acc
   ⟨(ru1 .x23 (by dc)).trans hxR.1,(ru1 .x24 (by dc)).trans hxR.2.1,(ru1 .x25 (by dc)).trans hxR.2.2⟩
   (fun i hi => (hco i hi).of_memEq fun _ _ => mu1 _)
  have hu2_x9:u2.getReg .x9=0x451c0#64:=(ru2 .x9 (by dc)).trans ((ru1 .x9 (by dc)).trans hx9)
  have hu2_x20:u2.getReg .x20=W64 (0x10000+24*idx):=(ru2 .x20 (by dc)).trans ((ru1 .x20 (by dc)).trans hx20)
  have hST:=symRun_safe_sound hStore (CodeAt.sub codeAt_ht_tree 68 5 (by decide +kernel)) u2 hu2_pc (by
   simp only [Result.obligsSafe,hStore.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
    hu2_x20,bv_add8,bv_add16,BVZ]
   exact ⟨ok_lo (by om) (by unfold VM_LO;om),ok_lo (by om) (by unfold VM_LO;om),ok_lo (by om) (by unfold VM_LO;om)⟩)
  have hu3_x20:(hStore.res.toState u2).getReg .x20=W64 (0x10000+24*(idx+1)):=by
   simp only [Result.toState,SGR,hStore.res,RegFile.get,E.eval,BinOp.eval,hu2_x20,h_bv_add24]
  have hu3_at:NatAt (hStore.res.toState u2) (0x10000+24*idx) (polyAt (2 ^ (idx / 512)*htRoot 3 ^ (idx % 512) % P_F) co):=by
   refine ⟨polyAt_lt _ _,?_,?_,?_⟩
   · simp only [Result.toState,SGM,hStore.res,memEval_cons,memEval_nil,Addr.eval,E.eval,BinOp.eval,
      hu2_x20,bv_add16,bv_add8,BVZ]
     rw [if_neg (by intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om),BVN (by om)] at this;om),
      if_neg (by intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om),BVN (by om)] at this;om),
      if_true];exact hu2_A.1
   · simp only [Result.toState,SGM,hStore.res,memEval_cons,memEval_nil,Addr.eval,E.eval,BinOp.eval,
      hu2_x20,bv_add16,bv_add8,BVZ]
     rw [if_neg (by intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om),BVN (by om)] at this;om),
      if_true];exact hu2_A.2.1
   · simp only [Result.toState,SGM,hStore.res,memEval_cons,memEval_nil,Addr.eval,E.eval,BinOp.eval,
      hu2_x20,bv_add16,bv_add8,BVZ,if_true];exact hu2_A.2.2
  have mu3:MemEqOutside [(0x10000+24*idx,0x10000+24*(idx+1))] u2 (hStore.res.toState u2):=fun a ha => by
   have ha':a.toNat < 0x10000+24*idx \/ 0x10000+24*(idx+1) ≤ a.toNat:=
    ha (0x10000+24*idx,0x10000+24*(idx+1)) (by simp)
   simp only [Result.toState,SGM,hStore.res,memEval_cons,memEval_nil,Addr.eval,E.eval,BinOp.eval,
    hu2_x20,bv_add16,bv_add8,BVZ]
   rw [if_neg (by intro h;rw [h,BVN (by om)] at ha';om),
    if_neg (by intro h;rw [h,BVN (by om)] at ha';om),
    if_neg (by intro h;rw [h,BVN (by om)] at ha';om)]
  have ru3:RegsPreserved [.x20] u2 (hStore.res.toState u2):=SymState.regsPreserved rfl u2 _
  have hmem03:MemEqOutside [(0x10000+24*idx,0x10000+24*(idx+1)),(0xfffd00,0xfffd30)] s (hStore.res.toState u2):=fun a ha =>
   (mu3 a (fun r hr => ha r (by simp at hr ⊢;exact .inl hr))).trans <|
   (mu2 a (fun r hr => ha r (by simp at hr ⊢;exact .inr hr))).trans (mu1 a)
  by_cases hrem0:rem'=0
  · subst hrem0
    have hidx_last:idx=9063:=by om
    have hpc3:(hStore.res.toState u2).pc=HT 194:=by
     simp only [Result.toState,SPC,hStore.res,E.eval,CmpOp.eval,BinOp.eval,hu2_x20,hu2_x9,h_bv_add24,hidx_last];dc
    refine ⟨hStore.res.toState u2,_,_,by simp only [hPtInit.res,hStore.res];om,
     by simp only [hPtInit.res,hStore.res];om,(hPI.trans hinn).trans hST,hpc3,
     (ru3 .x2 (by dc)).trans ((ru2 .x2 (by dc)).trans ((ru1 .x2 (by dc)).trans hx2)),
     (ru3 .x3 (by dc)).trans ((ru2 .x3 (by dc)).trans ((ru1 .x3 (by dc)).trans hx3)),
     fun k hlo hlt => by rw [show k=idx by om];exact hu3_at,
     fun a ha => hmem03 a (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl;have:=ha (0x10000+24*idx,0x451c0) (by simp);om;exact ha (0xfffd00,0xfffd30) (by simp))⟩
  · have hrempos:0 < rem':=Nat.pos_of_ne_zero hrem0
    have hpc3:(hStore.res.toState u2).pc=HT 73:=by
     have hlt:(W64 (0x10000+24*(idx+1))).ult 0x451c0#64=true:=by
      rw [BitVec.ult,decide_eq_true_eq,BVN (show 0x10000+24*(idx+1) < 2 ^ 64 by om)]
      show 0x10000+24*(idx+1) < 0x451c0;om
     simp only [Result.toState,SPC,hStore.res,E.eval,CmpOp.eval,BinOp.eval,hu2_x20,hu2_x9,h_bv_add24]
     rw [if_neg (by rw [hlt];dc)]
     rfl
    generalize hStore.res.toState u2=u3 at hST hu3_x20 hu3_at mu3 ru3 hmem03 hpc3
    have hu3_x2:u3.getReg .x2=0xfffd30#64:=(ru3 .x2 (by dc)).trans ((ru2 .x2 (by dc)).trans ((ru1 .x2 (by dc)).trans hx2))
    have hu3_x3:u3.getReg .x3=0x1000#64:=(ru3 .x3 (by dc)).trans ((ru2 .x3 (by dc)).trans ((ru1 .x3 (by dc)).trans hx3))
    have hu3_x8:u3.getReg .x8=W64 (idx / 512+1):=(ru3 .x8 (by dc)).trans ((ru2 .x8 (by dc)).trans ((ru1 .x8 (by dc)).trans hx8))
    have hu3_x9:u3.getReg .x9=0x451c0#64:=(ru3 .x9 (by dc)).trans hu2_x9
    have hu3_x18:u3.getReg .x18=0x6000#64:=(ru3 .x18 (by dc)).trans ((ru2 .x18 (by dc)).trans ((ru1 .x18 (by dc)).trans hx18))
    have hu3_x19:u3.getReg .x19=0x8920#64:=(ru3 .x19 (by dc)).trans ((ru2 .x19 (by dc)).trans ((ru1 .x19 (by dc)).trans hx19))
    have hu3_x22:u3.getReg .x22=W64 (512 - idx % 512):=(ru3 .x22 (by dc)).trans ((ru2 .x22 (by dc)).trans ((ru1 .x22 (by dc)).trans hx22))
    have hu3_xR:NatRegs u3 .x23 .x24 .x25 (2 ^ (idx / 512)*htRoot 3 ^ (idx % 512) % P_F):=
     ⟨(ru3 .x23 (by dc)).trans ((ru2 .x23 (by dc)).trans ((ru1 .x23 (by dc)).trans hxR.1)),
      (ru3 .x24 (by dc)).trans ((ru2 .x24 (by dc)).trans ((ru1 .x24 (by dc)).trans hxR.2.1)),
      (ru3 .x25 (by dc)).trans ((ru2 .x25 (by dc)).trans ((ru1 .x25 (by dc)).trans hxR.2.2))⟩
    have hu3_r0:u3.getMem 0xfffff0#64=W64 (htRoot 3 % 2 ^ 64):=
     (hmem03 0xfffff0#64 (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (right;change _ ≤ 0xfffff0;om))).trans hr0
    have hu3_r1:u3.getMem 0xfffff8#64=W64 (htRoot 3 / 2 ^ 64):=
     (hmem03 0xfffff8#64 (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (right;change _ ≤ 0xfffff8;om))).trans hr1
    have hSA:=symRun_safe_sound hStepA (CodeAt.sub codeAt_ht_tree 73 6 (by decide +kernel)) u3 hpc3 (by
     simp only [Result.obligsSafe,hStepA.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,hu3_x2];dc)
    have hu4_pc:(hStepA.res.toState u3).pc=HT 79:=rfl
    have hu4_A:NatRegs (hStepA.res.toState u3) .x10 .x11 .x12 (2 ^ (idx / 512)*htRoot 3 ^ (idx % 512) % P_F):=
     ⟨by simp only [Result.toState,SGR,hStepA.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hu3_xR.1,
      by simp only [Result.toState,SGR,hStepA.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hu3_xR.2.1,
      by simp only [Result.toState,SGR,hStepA.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hu3_xR.2.2⟩
    have hu4_B:NatRegs (hStepA.res.toState u3) .x14 .x15 .x16 (htRoot 3):=
     ⟨by simp only [Result.toState,SGR,hStepA.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,hu3_x2,show (0xfffd30#64:Word)+704#64=0xfffff0#64 from rfl];exact hu3_r0.trans (by dc),
      by simp only [Result.toState,SGR,hStepA.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,hu3_x2,show (0xfffd30#64:Word)+712#64=0xfffff8#64 from rfl];exact hu3_r1,
      by simp only [Result.toState,SGR,hStepA.res,RegFile.get,E.eval,BinOp.eval];dc⟩
    have ru4:RegsPreserved [.x10,.x11,.x12,.x14,.x15,.x16] u3 (hStepA.res.toState u3):=SymState.regsPreserved rfl u3 _
    have mu4:∀ a,(hStepA.res.toState u3).getMem a=u3.getMem a:=SymState.memEq_of_nil rfl u3 _
    generalize hStepA.res.toState u3=u4 at hSA hu4_pc hu4_A hu4_B ru4 mu4
    obtain ⟨u5,hc3,hu5_pc,_,hu5_ra,ru5,mu5⟩:=s54_call_safe (CodeAt.sub codeAt_ht_tree 79 1 (by decide +kernel))
     (tgt:=S54_PC_mulmod129) (off:=BitVec.ofInt 21 (-740)) rfl (by dc) u4 hu4_pc
    obtain ⟨u6,km2,cym2,hkm2,hcym2,hmul2,hu6_pc,hu6_A,ru6,mu6⟩:=s54_mulmod129_safe u5 hu5_pc 0xfffd30 _ _
     ((ru5 .x2 (by dc)).trans ((ru4 .x2 (by dc)).trans hu3_x2))
     (by dc) (by dc) (by dc) (Nat.mod_lt _ (by dc)) htRoot3_lt_P
     ⟨(ru5 .x10 (by dc)).trans hu4_A.1,(ru5 .x11 (by dc)).trans hu4_A.2.1,(ru5 .x12 (by dc)).trans hu4_A.2.2⟩
     ⟨(ru5 .x14 (by dc)).trans hu4_B.1,(ru5 .x15 (by dc)).trans hu4_B.2.1,(ru5 .x16 (by dc)).trans hu4_B.2.2⟩
    have hu6_pc':u6.pc=HT 80:=by rw [hu6_pc,hu5_ra];dc
    rw [pt_mul_root] at hu6_A
    have hu6_x22:u6.getReg .x22=W64 (512 - idx % 512):=
     (ru6 .x22 (by dc)).trans ((ru5 .x22 (by dc)).trans ((ru4 .x22 (by dc)).trans hu3_x22))
    have hSB1:=symRun_safe_sound hStepB1 (CodeAt.sub codeAt_ht_tree 80 5 (by decide +kernel)) u6 hu6_pc' trivial
    have hu7_x22:(hStepB1.res.toState u6).getReg .x22=W64 (511 - idx % 512):=by
     simp only [Result.toState,SGR,hStepB1.res,RegFile.get,E.eval,BinOp.eval,hu6_x22]
     rw [show 512 - idx % 512=(511 - idx % 512)+1 by om,h_bv_sub1]
    have hu7_xR:NatRegs (hStepB1.res.toState u6) .x23 .x24 .x25 (2 ^ (idx / 512)*htRoot 3 ^ (idx % 512+1) % P_F):=
     ⟨by simp only [Result.toState,SGR,hStepB1.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hu6_A.1,
      by simp only [Result.toState,SGR,hStepB1.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hu6_A.2.1,
      by simp only [Result.toState,SGR,hStepB1.res,RegFile.get,E.eval,BinOp.eval,BVZ];exact hu6_A.2.2⟩
    have ru7:RegsPreserved [.x22,.x23,.x24,.x25] u6 (hStepB1.res.toState u6):=SymState.regsPreserved rfl u6 _
    have mu7:∀ a,(hStepB1.res.toState u6).getMem a=u6.getMem a:=SymState.memEq_of_nil rfl u6 _
    have hstep07:SafeSteps s54KgImage s _ _ (hStepB1.res.toState u6):=
     ((((((hPI.trans hinn).trans hST).trans hSA).trans hc3).trans hmul2).trans hSB1)
    have hmem07:MemEqOutside [(0x10000+24*idx,0x10000+24*(idx+1)),(0xfffd00,0xfffd30)] s (hStepB1.res.toState u6):=fun a ha =>
     (mu7 a).trans <| (mu6 a (fun r hr => ha r (by simp at hr ⊢;exact .inr hr))).trans <|
     (mu5 a).trans <| (mu4 a).trans (hmem03 a ha)
    have hu7_at:NatAt (hStepB1.res.toState u6) (0x10000+24*idx) (polyAt (2 ^ (idx / 512)*htRoot 3 ^ (idx % 512) % P_F) co):=
     hu3_at.of_memEq fun m hm =>
      (mu7 _).trans <| (mu6 _ (by intro r hr;rcases (by simpa using hr:r=(0xfffd00,0xfffd30)) with rfl;rw [BVN (by om)];om)).trans <|
      (mu5 _).trans (mu4 _)
    have hu7_x2:(hStepB1.res.toState u6).getReg .x2=0xfffd30#64:=
     (ru7 .x2 (by dc)).trans ((ru6 .x2 (by dc)).trans ((ru5 .x2 (by dc)).trans ((ru4 .x2 (by dc)).trans hu3_x2)))
    have hu7_x3:(hStepB1.res.toState u6).getReg .x3=0x1000#64:=
     (ru7 .x3 (by dc)).trans ((ru6 .x3 (by dc)).trans ((ru5 .x3 (by dc)).trans ((ru4 .x3 (by dc)).trans hu3_x3)))
    have hu7_x8:(hStepB1.res.toState u6).getReg .x8=W64 (idx / 512+1):=
     (ru7 .x8 (by dc)).trans ((ru6 .x8 (by dc)).trans ((ru5 .x8 (by dc)).trans ((ru4 .x8 (by dc)).trans hu3_x8)))
    have hu7_x9:(hStepB1.res.toState u6).getReg .x9=0x451c0#64:=
     (ru7 .x9 (by dc)).trans ((ru6 .x9 (by dc)).trans ((ru5 .x9 (by dc)).trans ((ru4 .x9 (by dc)).trans hu3_x9)))
    have hu7_x18:(hStepB1.res.toState u6).getReg .x18=0x6000#64:=
     (ru7 .x18 (by dc)).trans ((ru6 .x18 (by dc)).trans ((ru5 .x18 (by dc)).trans ((ru4 .x18 (by dc)).trans hu3_x18)))
    have hu7_x19:(hStepB1.res.toState u6).getReg .x19=0x8920#64:=
     (ru7 .x19 (by dc)).trans ((ru6 .x19 (by dc)).trans ((ru5 .x19 (by dc)).trans ((ru4 .x19 (by dc)).trans hu3_x19)))
    have hu7_x20:(hStepB1.res.toState u6).getReg .x20=W64 (0x10000+24*(idx+1)):=
     (ru7 .x20 (by dc)).trans ((ru6 .x20 (by dc)).trans ((ru5 .x20 (by dc)).trans ((ru4 .x20 (by dc)).trans hu3_x20)))
    by_cases hlast:idx % 512=511
    · have hdiv1:(idx+1) / 512=idx / 512+1:=by om
      have hmod1:(idx+1) % 512=0:=by om
      have hc1_lt:idx / 512+1 < 18:=by om
      have hpc7:(hStepB1.res.toState u6).pc=HT 85:=by
       simp only [Result.toState,SPC,hStepB1.res,E.eval,CmpOp.eval,BinOp.eval,hu6_x22,hlast];dc
      generalize hStepB1.res.toState u6=u7 at hstep07 hmem07 hu7_at hu7_x2 hu7_x3 hu7_x8 hu7_x9 hu7_x18 hu7_x19 hu7_x20 hpc7
      have hSB2:=symRun_safe_sound hStepB2 (CodeAt.sub codeAt_ht_tree 85 1 (by decide +kernel)) u7 hpc7 trivial
      have hu8_pc:(hStepB2.res.toState u7).pc=HT 48:=rfl
      have ru8:RegsPreserved [] u7 (hStepB2.res.toState u7):=SymState.regsPreserved rfl u7 _
      have mu8:∀ a,(hStepB2.res.toState u7).getMem a=u7.getMem a:=SymState.memEq_of_nil rfl u7 _
      generalize hStepB2.res.toState u7=u8 at hSB2 hu8_pc ru8 mu8
      have hCO:=symRun_safe_sound hCoset (CodeAt.sub codeAt_ht_tree 48 6 (by decide +kernel)) u8 hu8_pc trivial
      have hu9_pc:(hCoset.res.toState u8).pc=HT 54:=rfl
      have hu9_x8:(hCoset.res.toState u8).getReg .x8=W64 ((idx+1) / 512+1):=by
       simp only [Result.toState,SGR,hCoset.res,RegFile.get,E.eval,BinOp.eval,(ru8 .x8 (by dc)).trans hu7_x8,hdiv1]
       rw [bv_add1]
      have hu9_x22:(hCoset.res.toState u8).getReg .x22=W64 (512 - (idx+1) % 512):=by
       rw [hmod1];rfl
      have hu9_xR:NatRegs (hCoset.res.toState u8) .x23 .x24 .x25 (2 ^ ((idx+1) / 512)*htRoot 3 ^ ((idx+1) % 512) % P_F):=by
       rw [hdiv1,hmod1,pow_zero,Nat.mul_one]
       have h2lt:2 ^ (idx / 512+1) < 2 ^ 18:=Nat.pow_lt_pow_right (by dc) hc1_lt
       have h2mod:2 ^ (idx / 512+1) % P_F=2 ^ (idx / 512+1):=NML (by unfold P_F;om)
       rw [h2mod]
       refine ⟨?_,?_,?_⟩
       · simp only [Result.toState,SGR,hCoset.res,RegFile.get,E.eval,BinOp.eval,(ru8 .x8 (by dc)).trans hu7_x8]
         exact bv_shl_two_pow _ hc1_lt
       · simp only [Result.toState,SGR,hCoset.res,RegFile.get,E.eval,BinOp.eval]
         rw [show 2 ^ (idx / 512+1) / 2 ^ 64=0 by om]
       · simp only [Result.toState,SGR,hCoset.res,RegFile.get,E.eval,BinOp.eval]
         rw [show 2 ^ (idx / 512+1) / 2 ^ 128=0 by om]
      have ru9:RegsPreserved [.x8,.x22,.x23,.x24,.x25] u8 (hCoset.res.toState u8):=SymState.regsPreserved rfl u8 _
      have mu9:∀ a,(hCoset.res.toState u8).getMem a=u8.getMem a:=SymState.memEq_of_nil rfl u8 _
      generalize hCoset.res.toState u8=u9 at hCO hu9_pc hu9_x8 hu9_x22 hu9_xR ru9 mu9
      have hmem09:MemEqOutside [(0x10000+24*idx,0x10000+24*(idx+1)),(0xfffd00,0xfffd30)] s u9:=fun a ha =>
       (mu9 a).trans ((mu8 a).trans (hmem07 a ha))
      obtain ⟨t,str,cyr,hstr,hcyr,hrest,ht_pc,ht_x2,ht_x3,ht_nat,ht_mem⟩:=ih (idx+1) (by om) hrempos u9
       hu9_pc ((ru9 .x2 (by dc)).trans ((ru8 .x2 (by dc)).trans hu7_x2))
       ((ru9 .x3 (by dc)).trans ((ru8 .x3 (by dc)).trans hu7_x3))
       hu9_x8 ((ru9 .x9 (by dc)).trans ((ru8 .x9 (by dc)).trans hu7_x9))
       ((ru9 .x18 (by dc)).trans ((ru8 .x18 (by dc)).trans hu7_x18))
       ((ru9 .x19 (by dc)).trans ((ru8 .x19 (by dc)).trans hu7_x19))
       ((ru9 .x20 (by dc)).trans ((ru8 .x20 (by dc)).trans hu7_x20))
       hu9_x22 hu9_xR
       ((hmem09 0xfffff0#64 (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (right;change _ ≤ 0xfffff0;om))).trans hr0)
       ((hmem09 0xfffff8#64 (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (right;change _ ≤ 0xfffff8;om))).trans hr1)
       (fun i hi => (hco i hi).of_memEq fun m hm =>
        hmem09 _ (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (rw [BVN (by om)];om)))
      refine ⟨t,_,_,by simp only [hPtInit.res,hStore.res,hStepA.res,hStepB1.res,hStepB2.res,hCoset.res];om,
       by simp only [hPtInit.res,hStore.res,hStepA.res,hStepB1.res,hStepB2.res,hCoset.res];om,
       ((hstep07.trans hSB2).trans hCO).trans hrest,ht_pc,ht_x2,ht_x3,?_,fun a ha => ?_⟩
      · intro k hlo hlt
        by_cases hkeq:k=idx
        · subst k
          exact (hu7_at.of_memEq fun m hm => (mu9 _).trans (mu8 _)).of_memEq fun m hm =>
           ht_mem _ (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*(idx+1),0x451c0) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (rw [BVN (by om)];om))
        · exact ht_nat k (by om) hlt
      · have ha1:=ha (0x10000+24*idx,0x451c0) (by simp)
        have ha2:=ha (0xfffd00,0xfffd30) (by simp)
        rw [ht_mem a (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*(idx+1),0x451c0) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl;om;exact ha2),
         hmem09 a (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl;om;exact ha2)]
    · have hdiv1:(idx+1) / 512=idx / 512:=by om
      have hmod1:(idx+1) % 512=idx % 512+1:=by om
      have hpc7:(hStepB1.res.toState u6).pc=HT 54:=by
       simp only [Result.toState,SPC,hStepB1.res,E.eval,CmpOp.eval,BinOp.eval,hu6_x22]
       rw [show 512 - idx % 512=(511 - idx % 512)+1 by om,h_bv_sub1]
       rw [if_pos (by change (!(W64 (511 - idx % 512)==0#64))=true;rw [Bool.not_eq_true',beq_eq_false_iff_ne];intro h;have:=congrArg BitVec.toNat h;rw [BVN (by om),show (0#64:Word).toNat=0 from rfl] at this;om)]
       rfl
      generalize hStepB1.res.toState u6=u7 at hstep07 hmem07 hu7_at hu7_x2 hu7_x3 hu7_x8 hu7_x9 hu7_x18 hu7_x19 hu7_x20 hu7_x22 hu7_xR hpc7
      rw [← hdiv1,← hmod1] at hu7_xR
      have hu7_x22':u7.getReg .x22=W64 (512 - (idx+1) % 512):=by rw [hu7_x22,hmod1];congr 1;om
      obtain ⟨t,str,cyr,hstr,hcyr,hrest,ht_pc,ht_x2,ht_x3,ht_nat,ht_mem⟩:=ih (idx+1) (by om) hrempos u7
       hpc7 hu7_x2 hu7_x3 (by rw [hu7_x8,hdiv1]) hu7_x9 hu7_x18 hu7_x19 hu7_x20 hu7_x22' hu7_xR
       ((hmem07 0xfffff0#64 (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (right;change _ ≤ 0xfffff0;om))).trans hr0)
       ((hmem07 0xfffff8#64 (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (right;change _ ≤ 0xfffff8;om))).trans hr1)
       (fun i hi => (hco i hi).of_memEq fun m hm =>
        hmem07 _ (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (rw [BVN (by om)];om)))
      refine ⟨t,_,_,by simp only [hPtInit.res,hStore.res,hStepA.res,hStepB1.res];om,
       by simp only [hPtInit.res,hStore.res,hStepA.res,hStepB1.res];om,
       hstep07.trans hrest,ht_pc,ht_x2,ht_x3,?_,fun a ha => ?_⟩
      · intro k hlo hlt
        by_cases hkeq:k=idx
        · subst k
          exact hu7_at.of_memEq fun m hm =>
           ht_mem _ (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*(idx+1),0x451c0) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl <;> (rw [BVN (by om)];om))
        · exact ht_nat k (by om) hlt
      · have ha1:=ha (0x10000+24*idx,0x451c0) (by simp)
        have ha2:=ha (0xfffd00,0xfffd30) (by simp)
        rw [ht_mem a (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*(idx+1),0x451c0) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl;om;exact ha2),
         hmem07 a (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*idx,0x10000+24*(idx+1)) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl;om;exact ha2)]
theorem s54_ht_ntt_safe (s:MachineState) (co:List Nat) (hlen:co.length=329)
    (hpc:s.pc=HT 41) (hx2:s.getReg .x2=0xfffd30#64) (hx3:s.getReg .x3=0x1000#64)
    (hr0:s.getMem 0xfffff0#64=W64 (htRoot 3 % 2 ^ 64))
    (hr1:s.getMem 0xfffff8#64=W64 (htRoot 3 / 2 ^ 64))
    (hco:∀ i < 329,NatAt s (0x6000+32*i) (co.getD i 0)) :
    ∃ t steps cyc,steps ≤ 1045000000 /\ cyc ≤ 1547000000 /\
     SafeSteps s54KgImage s steps cyc t /\
     t.pc=HT 194 /\ t.getReg .x2=0xfffd30#64 /\ t.getReg .x3=0x1000#64 /\
     (∀ lf < 412,∀ ch < 22,NodeAt t (W64 (0x10000+24*(22*lf+ch))) (startOf 3 co lf ch)) /\
     MemEqOutside [(0x6000,0x8920),(0x9000,0xd000),(0x10000,0x451c0),(0xfffcb8,0xfffd30)] s t:=by
 have hI:=symRun_safe_sound hInit (CodeAt.sub codeAt_ht_tree 41 7 (by decide +kernel)) s hpc trivial
 have hu0_pc:(hInit.res.toState s).pc=HT 48:=rfl
 have hu0_x8:(hInit.res.toState s).getReg .x8=0#64:=rfl
 have hu0_x9:(hInit.res.toState s).getReg .x9=0x451c0#64:=rfl
 have hu0_x18:(hInit.res.toState s).getReg .x18=0x6000#64:=rfl
 have hu0_x19:(hInit.res.toState s).getReg .x19=0x8920#64:=rfl
 have hu0_x20:(hInit.res.toState s).getReg .x20=0x10000#64:=rfl
 have ru0:RegsPreserved [.x8,.x9,.x18,.x19,.x20] s (hInit.res.toState s):=SymState.regsPreserved rfl s _
 have mu0:∀ a,(hInit.res.toState s).getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 generalize hInit.res.toState s=u0 at hI hu0_pc hu0_x8 hu0_x9 hu0_x18 hu0_x19 hu0_x20 ru0 mu0
 have hC:=symRun_safe_sound hCoset (CodeAt.sub codeAt_ht_tree 48 6 (by decide +kernel)) u0 hu0_pc trivial
 have hu1_pc:(hCoset.res.toState u0).pc=HT 54:=rfl
 have hu1_x8:(hCoset.res.toState u0).getReg .x8=W64 (0 / 512+1):=by
  simp only [Result.toState,SGR,hCoset.res,RegFile.get,E.eval,BinOp.eval,hu0_x8];rfl
 have hu1_x22:(hCoset.res.toState u0).getReg .x22=W64 (512 - 0 % 512):=rfl
 have hu1_xR:NatRegs (hCoset.res.toState u0) .x23 .x24 .x25 (2 ^ (0 / 512)*htRoot 3 ^ (0 % 512) % P_F):=
  ⟨by simp only [Result.toState,SGR,hCoset.res,RegFile.get,E.eval,BinOp.eval,hu0_x8];rfl,rfl,rfl⟩
 have ru1:RegsPreserved [.x8,.x22,.x23,.x24,.x25] u0 (hCoset.res.toState u0):=SymState.regsPreserved rfl u0 _
 have mu1:∀ a,(hCoset.res.toState u0).getMem a=u0.getMem a:=SymState.memEq_of_nil rfl u0 _
 generalize hCoset.res.toState u0=u1 at hC hu1_pc hu1_x8 hu1_x22 hu1_xR ru1 mu1
 obtain ⟨t,st,cy,hst,hcy,hpts,ht_pc,ht_x2,ht_x3,hnat,hmt⟩:=horner_points co hlen 9064 0 rfl (by dc) u1
  hu1_pc ((ru1 .x2 (by dc)).trans ((ru0 .x2 (by dc)).trans hx2))
  ((ru1 .x3 (by dc)).trans ((ru0 .x3 (by dc)).trans hx3))
  hu1_x8 ((ru1 .x9 (by dc)).trans hu0_x9)
  ((ru1 .x18 (by dc)).trans hu0_x18) ((ru1 .x19 (by dc)).trans hu0_x19)
  ((ru1 .x20 (by dc)).trans hu0_x20) hu1_x22 hu1_xR
  ((mu1 _).trans ((mu0 _).trans hr0)) ((mu1 _).trans ((mu0 _).trans hr1))
  (fun i hi => (hco i hi).of_memEq fun _ _ => (mu1 _).trans (mu0 _))
 refine ⟨t,_,_,by simp only [hInit.res,hCoset.res];om,by simp only [hInit.res,hCoset.res];om,
  (hI.trans hC).trans hpts,ht_pc,ht_x2,ht_x3,?_,fun a ha => ?_⟩
 · intro lf hlf ch hch
   have h1:=hnat (22*lf+ch) (Nat.zero_le _) (by om)
   have hpt:2 ^ ((22*lf+ch) / 512)*htRoot 3 ^ ((22*lf+ch) % 512) % P_F=htPoint 3 lf ch:=by
    unfold htPoint htL htSize;simp only [Nat.mul_comm lf 22];rfl
   rw [hpt] at h1
   exact h1.toNodeAt
 · have ha3:=ha (0x10000,0x451c0) (by simp)
   have ha4:=ha (0xfffcb8,0xfffd30) (by simp)
   exact (hmt a (by intro r hr;rcases (by simpa using hr:r=(0x10000+24*0,0x451c0) \/ r=(0xfffd00,0xfffd30)) with rfl | rfl;simpa using ha3;om)).trans ((mu1 a).trans (mu0 a))
shrincs_block rfcDisp0    :=rawRun {} ((CODE_run_fold_chain.drop  0).take  3) (RFC  0)  6
shrincs_block rfcDisp13   :=rawRun {} ((CODE_run_fold_chain.drop  3).take  1) (RFC  3)  4
shrincs_block rfcSet13    :=rawRun {} ((CODE_run_fold_chain.drop  4).take  6) (RFC  4) 10
shrincs_block rfcDisp17   :=rawRun {} ((CODE_run_fold_chain.drop 10).take  2) (RFC 10)  4
shrincs_block rfcSet17    :=rawRun {} ((CODE_run_fold_chain.drop 12).take  6) (RFC 12) 10
shrincs_block rfcDisp19   :=rawRun {} ((CODE_run_fold_chain.drop 18).take  2) (RFC 18)  4
shrincs_block rfcSet19    :=rawRun {} ((CODE_run_fold_chain.drop 20).take  5) (RFC 20) 10
shrincs_block rfcPairHi   :=rawRun {} ((CODE_run_fold_chain.drop 25).take  3) (RFC 25)  6
shrincs_block rfcPairW0   :=rawRun {} ((CODE_run_fold_chain.drop 28).take  2) (RFC 28)  4
shrincs_block rfcPairW1   :=rawRun {} ((CODE_run_fold_chain.drop 30).take  2) (RFC 30)  4
shrincs_block rfcPairW2   :=rawRun {} ((CODE_run_fold_chain.drop 32).take  2) (RFC 32)  4
shrincs_block rfcPairW3   :=rawRun {} ((CODE_run_fold_chain.drop 34).take  2) (RFC 34)  4
shrincs_block rfcPairNxt  :=rawRun {} ((CODE_run_fold_chain.drop 36).take  5) (RFC 36)  8
shrincs_block rfcPtrHi    :=rawRun {} ((CODE_run_fold_chain.drop 41).take  7) (RFC 41) 10
shrincs_block rfcPtrLo    :=rawRun {} ((CODE_run_fold_chain.drop 48).take  1) (RFC 48)  4
shrincs_block rfcLoopInit :=rawRun {} ((CODE_run_fold_chain.drop 49).take  9) (RFC 49) 12
shrincs_block rfcStepPre  :=rawRun {} ((CODE_run_fold_chain.drop 58).take  2) (RFC 58)  4
shrincs_block rfcDec17    :=rawRun {} ((CODE_run_fold_chain.drop 61).take  1) (RFC 61)  4
shrincs_block rfcStepStore:=rawRun {} ((CODE_run_fold_chain.drop 62).take  7) (RFC 62) 10
shrincs_block rfcStepPost :=rawRun {} ((CODE_run_fold_chain.drop 70).take 12) (RFC 70) 16
shrincs_block rfcRet      :=rawRun {} ((CODE_run_fold_chain.drop 82).take  3) (RFC 82)  6
private def hiBitsOf (v:S54F.Table):Nat -> Nat
 | 0 => 0
 | c+1 => hiBitsOf v c ||| (nodeHiBit (v c 42) <<< c)
private theorem hiBitsOf_lt (v:S54F.Table) (c:Nat):hiBitsOf v c < 2 ^ c:=by
 induction c with
 | zero => simp [hiBitsOf]
 | succ c ih =>
  rw [hiBitsOf,Nat.shiftLeft_eq]
  have hbit:=nodeHiBit_lt2 (v c 42)
  have h1:nodeHiBit (v c 42)*2 ^ c < 2 ^ (c+1):=by
   rw [pow_succ]
   rcases (by om:nodeHiBit (v c 42)=0 \/ nodeHiBit (v c 42)=1) with h | h <;>
    (rw [h];have:=Nat.one_le_two_pow (n:=c);om)
  exact Nat.or_lt_two_pow (ih.trans (Nat.pow_lt_pow_right (by dc) (by om))) h1
private theorem hiBitsOf_testBit (v:S54F.Table) (c k:Nat) :
    (hiBitsOf v c).testBit k=(decide (k < c) && (nodeHiBit (v k 42)).testBit 0):=by
 induction c with
 | zero => simp [hiBitsOf]
 | succ c ih =>
  rw [hiBitsOf,Nat.testBit_or,ih,Nat.testBit_shiftLeft]
  by_cases hkc:k < c
  · have h1:decide (k < c+1)=true:=decide_eq_true (by om)
    have h2:decide (k < c)=true:=decide_eq_true hkc
    have h3:decide (c ≤ k)=false:=decide_eq_false (by om)
    rw [h1,h2,h3];simp only [Bool.true_and,Bool.false_and,Bool.or_false]
  · by_cases hkeq:k=c
    · subst hkeq
      simp [Nat.sub_self]
    · have h1:decide (k < c+1)=false:=decide_eq_false (by om)
      have h2:decide (k < c)=false:=decide_eq_false hkc
      have h3:k - c ≥ 1:=by om
      have hbit:(nodeHiBit (v c 42)).testBit (k - c)=false:=by
       have:=nodeHiBit_lt2 (v c 42)
       exact Nat.testBit_eq_false_of_lt (by
        have hpow:2 ≤ 2 ^ (k - c):=by
         calc 2=2 ^ 1:=by dc
          _ ≤ 2 ^ (k - c):=Nat.pow_le_pow_right (by dc) h3
        om)
      rw [h1,h2,hbit];simp only [Bool.false_and,Bool.and_false,Bool.or_false]
private theorem hiBit_testBit0 (x:Node):(nodeHiBit x).testBit 0=decide (nodeHiBit x=1):=by
 have:=nodeHiBit_lt2 x
 rcases (by om:nodeHiBit x=0 \/ nodeHiBit x=1) with h | h <;> rw [h] <;> dc
private theorem hiBitsOf_pair2 (v:S54F.Table) (c k:Nat) (hk:k < c) :
    ((hiBitsOf v c >>> k) &&& 3) =
     nodeHiBit (v k 42)+2*(if k+1 < c then nodeHiBit (v (k+1) 42) else 0):=by
 apply Nat.eq_of_testBit_eq
 intro b
 rw [Nat.testBit_and,Nat.testBit_shiftRight]
 have hb0:=nodeHiBit_lt2 (v k 42)
 have hb1:(if k+1 < c then nodeHiBit (v (k+1) 42) else 0) < 2:=by
  split_ifs;exact nodeHiBit_lt2 _;dc
 rcases (by om:b=0 \/ b=1 \/ 2 ≤ b) with rfl | rfl | hb2
 · rw [hiBitsOf_testBit,Nat.add_zero,decide_eq_true hk,Bool.true_and,hiBit_testBit0]
   simp only [show (3:Nat).testBit 0=true from rfl,Bool.and_true]
   generalize nodeHiBit (v k 42)=x at hb0 ⊢
   generalize (if k+1 < c then nodeHiBit (v (k+1) 42) else 0)=y at hb1 ⊢
   interval_cases x <;> interval_cases y <;> dc
 · rw [hiBitsOf_testBit,show (3:Nat).testBit 1=true from rfl,Bool.and_true]
   by_cases hk1:k+1 < c
   · rw [decide_eq_true hk1,Bool.true_and,if_pos hk1,hiBit_testBit0]
     rw [if_pos hk1] at hb1
     generalize nodeHiBit (v k 42)=x at hb0 ⊢
     generalize nodeHiBit (v (k+1) 42)=y at hb1 ⊢
     interval_cases x <;> interval_cases y <;> dc
   · rw [decide_eq_false hk1,Bool.false_and,if_neg hk1,Nat.mul_zero,Nat.add_zero]
     generalize nodeHiBit (v k 42)=x at hb0 ⊢
     interval_cases x <;> dc
 · have h3:(3:Nat).testBit b=false:=Nat.testBit_eq_false_of_lt (by
    calc 3 < 2 ^ 2:=by dc
     _ ≤ 2 ^ b:=Nat.pow_le_pow_right (by dc) hb2)
   have hsum:nodeHiBit (v k 42)+2*(if k+1 < c then nodeHiBit (v (k+1) 42) else 0) < 2 ^ b:=by
    have:4 ≤ 2 ^ b:=by calc 4=2 ^ 2:=by dc
     _ ≤ 2 ^ b:=Nat.pow_le_pow_right (by dc) hb2
    om
   rw [h3,Bool.and_false,Nat.testBit_eq_false_of_lt hsum]
private theorem hiBitsOf_top3 (v:S54F.Table) :
    hiBitsOf v 22 >>> 19=hiMaskOf (Survive.Fold91.row91 3 |>.roots v):=by
 have hroots:(Survive.Fold91.row91 3).roots v=[v 19 42,v 20 42,v 21 42]:=rfl
 rw [hroots]
 have hm:hiMaskOf [v 19 42,v 20 42,v 21 42] =
     nodeHiBit (v 19 42)+2*nodeHiBit (v 20 42)+4*nodeHiBit (v 21 42):=by
  simp [hiMaskOf];ring
 rw [hm]
 apply Nat.eq_of_testBit_eq;intro b
 rw [Nat.testBit_shiftRight,hiBitsOf_testBit]
 have h19:=nodeHiBit_lt2 (v 19 42)
 have h20:=nodeHiBit_lt2 (v 20 42)
 have h21:=nodeHiBit_lt2 (v 21 42)
 rcases (by om:b=0 \/ b=1 \/ b=2 \/ 3 ≤ b) with rfl | rfl | rfl | hb3
 · rw [decide_eq_true (by dc),Bool.true_and,hiBit_testBit0]
   generalize nodeHiBit (v 19 42)=a at h19 ⊢;generalize nodeHiBit (v 20 42)=c at h20 ⊢;generalize nodeHiBit (v 21 42)=d at h21 ⊢
   interval_cases a <;> interval_cases c <;> interval_cases d <;> dc
 · rw [decide_eq_true (by dc),Bool.true_and,hiBit_testBit0]
   generalize nodeHiBit (v 19 42)=a at h19 ⊢;generalize nodeHiBit (v 20 42)=c at h20 ⊢;generalize nodeHiBit (v 21 42)=d at h21 ⊢
   interval_cases a <;> interval_cases c <;> interval_cases d <;> dc
 · rw [decide_eq_true (by dc),Bool.true_and,hiBit_testBit0]
   generalize nodeHiBit (v 19 42)=a at h19 ⊢;generalize nodeHiBit (v 20 42)=c at h20 ⊢;generalize nodeHiBit (v 21 42)=d at h21 ⊢
   interval_cases a <;> interval_cases c <;> interval_cases d <;> dc
 · rw [decide_eq_false (by om),Bool.false_and]
   have hlt:nodeHiBit (v 19 42)+2*nodeHiBit (v 20 42)+4*nodeHiBit (v 21 42) < 2 ^ b:=by
    have:8 ≤ 2 ^ b:=by calc 8=2 ^ 3:=by dc
     _ ≤ 2 ^ b:=Nat.pow_le_pow_right (by dc) hb3
    om
   exact (Nat.testBit_eq_false_of_lt hlt).symm
private theorem paddedFoldTable_row91_3_len:(paddedFoldTable (row91 3)).length=1552:=by
 rw [← ShrincsGolfCandidate.S2769.Machine.FoldGen.tabWords_odd3,
  ShrincsGolfCandidate.S2769.Machine.FoldGen.wordsLE_length',
  ShrincsGolfCandidate.S2769.Machine.FoldGen.pairWords_length,
  ShrincsGolfCandidate.S2769.Machine.FoldGen.tabCells_length _ _ _ (by dc)]
 rfl
private theorem dataAt_row91_3_keep {s t:MachineState} {base:Nat}
    (hro:DataAt (paddedFoldTable (row91 3)) base s)
    (hm:∀ i,8*i < 1552 -> t.getMem (W64 (base+8*i))=s.getMem (W64 (base+8*i))) :
    DataAt (paddedFoldTable (row91 3)) base t:=fun i hi =>
 (hm i (paddedFoldTable_row91_3_len ▸ hi)).trans (hro i hi)
private theorem bv_sub_ofNat_eq {a b:Nat} (hb:b ≤ a) (ha:a < 2 ^ 64) :
    W64 a - W64 b=W64 (a - b):=by
 apply BVE
 rw [BitVec.toNat_sub,BVN ha,BVN (by om),BVN (by om)]
 om
private theorem getHalfword_mem_shift (s:MachineState) (p d:Word)
    (hbo:byteOffset (p+d)=byteOffset p)
    (hal:alignToDword (p+d) - d=alignToDword p) :
    ({ s with mem:=fun a => s.getMem (a - d) }:MachineState).getHalfword (p+d) =
     s.getHalfword p:=by
 unfold MachineState.getHalfword MachineState.getMem
 dsimp only
 rw [hbo,hal]
private theorem s54_fold_lhu {s:MachineState}
    (ro:DataAt (paddedFoldTable (Survive.Fold91.row91 3)) 0x3900 s) {c st n:Nat}
    (hc:c < 22) (lo:13 ≤ c) (height:st+(n+1)=42) :
    let ptr:=W64 (0x3900+(c - 13)*172+(n+1)*4)
    safeAccessValid ptr 2=true /\
    (s.getHalfword ptr).zeroExtend 64=W64 (Survive.Fold91.sourceAt (Survive.Fold91.row91 3) c st) /\
    ptr+18446744073709551612#64=W64 (0x3900+(c - 13)*172+n*4):=by
 intro ptr
 have htb3:Survive.Fold91.tabBase 3=0xff3c90:=rfl
 let Δ:Word:=W64 0xff0390
 have hptr_toNat:ptr.toNat=0x3900+(c - 13)*172+(n+1)*4:=by
  clear ro;exact BVN (by om)
 have hptrΔ_eq:ptr+Δ=W64 (0xff3c90+(c - 13)*172+(n+1)*4):=by
  clear ro
  rw [show ptr+Δ=W64 ((0x3900+(c - 13)*172+(n+1)*4)+0xff0390) from bv_ofNat_add _ _]
  exact congrArg (W64) (by om)
 have hptrΔ_toNat:(ptr+Δ).toNat=0xff3c90+(c - 13)*172+(n+1)*4:=by
  clear ro;rw [hptrΔ_eq,BVN (by om)]
 have hptr_eq:Survive.Fold91.pointerBase (Survive.Fold91.tabBase 3) 3 c (n+1)=ptr+Δ:=by
  clear ro
  rw [hptrΔ_eq]
  unfold Survive.Fold91.pointerBase Survive.Fold91.tabOffset
  rw [htb3,show (Survive.Fold91.row91 3).plain=13 from rfl,
   show htW ((3:Fin 4):Nat)=43 from rfl]
  exact congrArg (W64) (by om)
 let s':MachineState:={ s with mem:=fun a => s.getMem (a - Δ) }
 have hro':DataAt (paddedFoldTable (Survive.Fold91.row91 3)) (Survive.Fold91.tabBase 3) s':=by
  intro i hi
  have hi':8*i < 1552:=paddedFoldTable_row91_3_len ▸ hi
  have hsub:W64 (Survive.Fold91.tabBase 3+8*i) - Δ=W64 (0x3900+8*i):=by
   clear hi ro
   rw [htb3,bv_sub_ofNat_eq (by om) (by om)]
   exact congrArg (W64) (by om)
  exact (congrArg s.getMem hsub).trans (ro i hi)
 have hlu:=Survive.Fold91.lookup_source_base 3 (Survive.Fold91.tabBounds 3) hro' (by exact hc) lo
  (show st+(n+1)=(Survive.Fold91.row91 3).top c from height)
 have hbo:byteOffset (ptr+Δ)=byteOffset ptr:=by
  clear ro hro' hlu
  rw [byteOffset_eq,byteOffset_eq,hptrΔ_toNat,hptr_toNat];om
 have hΔ:Δ.toNat=0xff0390:=BVN (by dc)
 have hal:alignToDword (ptr+Δ) - Δ=alignToDword ptr:=by
  clear ro hro' hlu
  apply BVE
  rw [BitVec.toNat_sub,alignToDword_toNat,alignToDword_toNat,hptrΔ_toNat,hptr_toNat,hΔ]
  om
 have hhw:s'.getHalfword (ptr+Δ)=s.getHalfword ptr :=
  getHalfword_mem_shift s ptr Δ hbo hal
 refine ⟨safeAccessValid_of_nat ptr 2
     (by clear ro hro' hlu;rw [hptr_toNat];unfold MEMORY_BYTES;om)
     (by clear ro hro' hlu;rw [hptr_toNat];om)
     (.inl (by clear ro hro' hlu;rw [hptr_toNat];unfold VM_LO;om)),
  by rw [← hhw,← hptr_eq];exact hlu.2.1,?_⟩
 clear ro hro' hlu
 have hadd:ptr=W64 (0x3900+(c - 13)*172+n*4)+4#64:=by
  rw [bv_ofNat_add];exact congrArg (W64) (by om)
 rw [hadd,BitVec.add_assoc,show (4#64:Word)+18446744073709551612#64=0#64 by dc,BVZ]
private theorem s54_rfc_stage_pairs (v:S54F.Table) (c:Nat) (hc:c ≤ 22) (cnt:Nat) :
    ∀ (p0 k0:Nat) (s:MachineState),
     p0+cnt ≤ 10 -> cnt > 0 -> k0+2*cnt ≤ 20 ->
     s.pc=RFC 25 ->
     s.getReg .x28=W64 (0x1000+16*k0) ->
     s.getReg .x7=W64 (pairA p0) ->
     s.getReg .x30=W64 (hiBitsOf v c >>> k0) ->
     s.getReg .x29=W64 cnt ->
     (∀ k,k0 ≤ k -> k < k0+2*cnt ->
      Survive.Fold91.lowAt s (0x1610+16*k) (if k < c then v k 42 else 0)) ->
     ∃ t,SafeSteps s54KgImage s (16*cnt) (16*cnt) t /\
      t.pc=RFC 41 /\
      (∀ j < cnt,
       let k:=k0+2*j
       t.getMem (W64 (pairA (p0+j))) =
        Survive.Fold91.upperPair (if k < c then v k 42 else 0) (if k+1 < c then v (k+1) 42 else 0) /\
       Survive.Fold91.lowAt t (pairA (p0+j)+40) (if k < c then v k 42 else 0) /\
       Survive.Fold91.lowAt t (pairA (p0+j)+56) (if k+1 < c then v (k+1) 42 else 0)) /\
      RegsPreserved [.x7,.x28,.x29,.x30,.x31] s t /\
      MemEqOutside [(pairA p0,pairA (p0+cnt))] s t /\
      (∀ p < 10,t.getMem (W64 (pairA p+16))=s.getMem (W64 (pairA p+16))):=by
 have hmb:=mem_bytes_val_ht;have hvl:=vm_lo_val_ht
 induction cnt with
 | zero => intro _ _ _ _ h;om
 | succ cnt ih =>
  intro p0 k0 s hp0 _ hk0 hpc hx28 hx7 hx30 hx29 hslots
  have hlo:∀ {a:Nat},a % 8=0 -> a+8 ≤ 0x4000 -> safeAccessValid (W64 a) 8=true :=
   fun h8 hhi => safeAccessValid_of_align8 h8 (by om) (.inl (by om))
  have hhi:=symRun_safe_sound rfcPairHi (CodeAt.sub codeAt_run_fold_chain 25 3 (by dc)) s hpc (by
   simp only [Result.obligsSafe,rfcPairHi.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hx7,BVZ]
   exact hlo (by unfold pairA;om) (by unfold pairA;om))
  obtain ⟨u1,hu1_eq⟩:∃ u,u=rfcPairHi.res.toState s:=⟨_,rfl⟩
  rw [← hu1_eq] at hhi
  have hu1_pc:u1.pc=RFC 28:=hu1_eq ▸ rfl
  have hu1_rp:RegsPreserved [.x31] s u1:=fun r hr => hu1_eq ▸ SymState.regsPreserved rfl s _ r hr
  have hu1_x7:u1.getReg .x7=W64 (pairA p0):=(hu1_rp .x7 (by dc)).trans hx7
  have hu1_x28:u1.getReg .x28=W64 (0x1000+16*k0):=(hu1_rp .x28 (by dc)).trans hx28
  have hu1_getMem:∀ a,u1.getMem a=if a=W64 (pairA p0) then
      ((W64 (hiBitsOf v c >>> k0) &&& 3#64) <<< 41) else s.getMem a:=fun a => by
   rw [hu1_eq]
   simp only [Result.toState,SGM,rfcPairHi.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,BinOp.eval,hx7,hx30,BVZ];rfl
  have ha28_0:W64 (0x1000+16*k0)+1552#64=W64 (0x1610+16*k0):=by
   rw [bv_ofNat_add];exact congrArg (W64) (by om)
  have ha28_1:W64 (0x1000+16*k0)+1560#64=W64 (0x1610+16*k0+8):=by
   rw [bv_ofNat_add];exact congrArg (W64) (by om)
  have ha28_2:W64 (0x1000+16*k0)+1568#64=W64 (0x1610+16*(k0+1)):=by
   rw [bv_ofNat_add];exact congrArg (W64) (by om)
  have ha28_3:W64 (0x1000+16*k0)+1576#64=W64 (0x1610+16*(k0+1)+8):=by
   rw [bv_ofNat_add];exact congrArg (W64) (by om)
  have ha7_0:W64 (pairA p0)+40#64=W64 (pairA p0+40):=bv_ofNat_add _ 40
  have ha7_1:W64 (pairA p0)+48#64=W64 (pairA p0+48):=bv_ofNat_add _ 48
  have ha7_2:W64 (pairA p0)+56#64=W64 (pairA p0+56):=bv_ofNat_add _ 56
  have ha7_3:W64 (pairA p0)+64#64=W64 (pairA p0+64):=bv_ofNat_add _ 64
  have hw0:=symRun_safe_sound rfcPairW0 (CodeAt.sub codeAt_run_fold_chain 28 2 (by dc)) u1 hu1_pc (by
   simp only [Result.obligsSafe,rfcPairW0.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hu1_x28,hu1_x7,ha28_0,ha7_0]
   exact ⟨hlo (by unfold pairA;om) (by unfold pairA;om),hlo (by om) (by om)⟩)
  obtain ⟨u2,hu2_eq⟩:∃ u,u=rfcPairW0.res.toState u1:=⟨_,rfl⟩
  rw [← hu2_eq] at hw0
  have hu2_pc:u2.pc=RFC 30:=hu2_eq ▸ rfl
  have hu2_rp:RegsPreserved [.x31] u1 u2:=fun r hr => hu2_eq ▸ SymState.regsPreserved rfl u1 _ r hr
  have hu2_x28:u2.getReg .x28=W64 (0x1000+16*k0):=(hu2_rp .x28 (by dc)).trans hu1_x28
  have hu2_x7:u2.getReg .x7=W64 (pairA p0):=(hu2_rp .x7 (by dc)).trans hu1_x7
  have hw1:=symRun_safe_sound rfcPairW1 (CodeAt.sub codeAt_run_fold_chain 30 2 (by dc)) u2 hu2_pc (by
   simp only [Result.obligsSafe,rfcPairW1.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hu2_x28,hu2_x7,ha28_1,ha7_1]
   exact ⟨hlo (by unfold pairA;om) (by unfold pairA;om),hlo (by om) (by om)⟩)
  obtain ⟨u3,hu3_eq⟩:∃ u,u=rfcPairW1.res.toState u2:=⟨_,rfl⟩
  rw [← hu3_eq] at hw1
  have hu3_pc:u3.pc=RFC 32:=hu3_eq ▸ rfl
  have hu3_rp:RegsPreserved [.x31] u2 u3:=fun r hr => hu3_eq ▸ SymState.regsPreserved rfl u2 _ r hr
  have hu3_x28:u3.getReg .x28=W64 (0x1000+16*k0):=(hu3_rp .x28 (by dc)).trans hu2_x28
  have hu3_x7:u3.getReg .x7=W64 (pairA p0):=(hu3_rp .x7 (by dc)).trans hu2_x7
  have hw2:=symRun_safe_sound rfcPairW2 (CodeAt.sub codeAt_run_fold_chain 32 2 (by dc)) u3 hu3_pc (by
   simp only [Result.obligsSafe,rfcPairW2.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hu3_x28,hu3_x7,ha28_2,ha7_2]
   exact ⟨hlo (by unfold pairA;om) (by unfold pairA;om),hlo (by om) (by om)⟩)
  obtain ⟨u4,hu4_eq⟩:∃ u,u=rfcPairW2.res.toState u3:=⟨_,rfl⟩
  rw [← hu4_eq] at hw2
  have hu4_pc:u4.pc=RFC 34:=hu4_eq ▸ rfl
  have hu4_rp:RegsPreserved [.x31] u3 u4:=fun r hr => hu4_eq ▸ SymState.regsPreserved rfl u3 _ r hr
  have hu4_x28:u4.getReg .x28=W64 (0x1000+16*k0):=(hu4_rp .x28 (by dc)).trans hu3_x28
  have hu4_x7:u4.getReg .x7=W64 (pairA p0):=(hu4_rp .x7 (by dc)).trans hu3_x7
  have hw3:=symRun_safe_sound rfcPairW3 (CodeAt.sub codeAt_run_fold_chain 34 2 (by dc)) u4 hu4_pc (by
   simp only [Result.obligsSafe,rfcPairW3.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hu4_x28,hu4_x7,ha28_3,ha7_3]
   exact ⟨hlo (by unfold pairA;om) (by unfold pairA;om),hlo (by om) (by om)⟩)
  obtain ⟨u5,hu5_eq⟩:∃ u,u=rfcPairW3.res.toState u4:=⟨_,rfl⟩
  rw [← hu5_eq] at hw3
  have hu5_pc:u5.pc=RFC 36:=hu5_eq ▸ rfl
  have hu5_rp:RegsPreserved [.x31] u4 u5:=fun r hr => hu5_eq ▸ SymState.regsPreserved rfl u4 _ r hr
  have hu5_all_rp:RegsPreserved [.x31] s u5:=fun r hr =>
   (hu5_rp r hr).trans ((hu4_rp r hr).trans ((hu3_rp r hr).trans ((hu2_rp r hr).trans (hu1_rp r hr))))
  have hu5_x28:u5.getReg .x28=W64 (0x1000+16*k0):=(hu5_all_rp .x28 (by dc)).trans hx28
  have hu5_x7:u5.getReg .x7=W64 (pairA p0):=(hu5_all_rp .x7 (by dc)).trans hx7
  have hu5_x30:u5.getReg .x30=W64 (hiBitsOf v c >>> k0):=(hu5_all_rp .x30 (by dc)).trans hx30
  have hu5_x29:u5.getReg .x29=W64 (cnt+1):=(hu5_all_rp .x29 (by dc)).trans hx29
  have hnxt:=symRun_safe_sound rfcPairNxt (CodeAt.sub codeAt_run_fold_chain 36 5 (by dc)) u5 hu5_pc trivial
  obtain ⟨u6,hu6_eq⟩:∃ u,u=rfcPairNxt.res.toState u5:=⟨_,rfl⟩
  rw [← hu6_eq] at hnxt
  have hsteps1:SafeSteps s54KgImage s 16 16 u6 :=
   SafeSteps.of_eq (((((hhi.trans hw0).trans hw1).trans hw2).trans hw3).trans hnxt)
    (by simp only [rfcPairHi.res,rfcPairW0.res,rfcPairW1.res,rfcPairW2.res,rfcPairW3.res,rfcPairNxt.res])
    (by simp only [rfcPairHi.res,rfcPairW0.res,rfcPairW1.res,rfcPairW2.res,rfcPairW3.res,rfcPairNxt.res])
  have hu6_mem:∀ a:Word,u6.getMem a =
      if a=W64 (pairA p0+64) then s.getMem (W64 (0x1610+16*(k0+1)+8))
      else if a=W64 (pairA p0+56) then s.getMem (W64 (0x1610+16*(k0+1)))
      else if a=W64 (pairA p0+48) then s.getMem (W64 (0x1610+16*k0+8))
      else if a=W64 (pairA p0+40) then s.getMem (W64 (0x1610+16*k0))
      else if a=W64 (pairA p0) then ((W64 (hiBitsOf v c >>> k0) &&& 3#64) <<< 41)
      else s.getMem a:=by
   have hne_s:∀ {x y:Nat},x < 0x2000 -> 0x3600 ≤ y -> y < 0x4000 ->
       W64 x ≠ W64 y:=fun hx hy1 hy2 =>
    Survive.Fold91.ofNat_ne (by om) (by om) (by om)
   have hm2:∀ a,u2.getMem a=if a=W64 (pairA p0+40) then s.getMem (W64 (0x1610+16*k0)) else u1.getMem a:=fun a => by
    rw [hu2_eq]
    simp only [Result.toState,SGM,rfcPairW0.res,memEval_cons,memEval_nil,
     Addr.eval,E.eval,BinOp.eval,hu1_x28,hu1_x7,ha28_0,ha7_0,hu1_getMem]
    rw [if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om))]
   have hm3:∀ a,u3.getMem a=if a=W64 (pairA p0+48) then s.getMem (W64 (0x1610+16*k0+8)) else u2.getMem a:=fun a => by
    rw [hu3_eq]
    simp only [Result.toState,SGM,rfcPairW1.res,memEval_cons,memEval_nil,
     Addr.eval,E.eval,BinOp.eval,hu2_x28,hu2_x7,ha28_1,ha7_1,hm2,hu1_getMem]
    rw [if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om)),
     if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om))]
   have hm4:∀ a,u4.getMem a=if a=W64 (pairA p0+56) then s.getMem (W64 (0x1610+16*(k0+1))) else u3.getMem a:=fun a => by
    rw [hu4_eq]
    simp only [Result.toState,SGM,rfcPairW2.res,memEval_cons,memEval_nil,
     Addr.eval,E.eval,BinOp.eval,hu3_x28,hu3_x7,ha28_2,ha7_2,hm3,hm2,hu1_getMem]
    rw [if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om)),
     if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om)),
     if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om))]
   have hm5:∀ a,u5.getMem a=if a=W64 (pairA p0+64) then s.getMem (W64 (0x1610+16*(k0+1)+8)) else u4.getMem a:=fun a => by
    rw [hu5_eq]
    simp only [Result.toState,SGM,rfcPairW3.res,memEval_cons,memEval_nil,
     Addr.eval,E.eval,BinOp.eval,hu4_x28,hu4_x7,ha28_3,ha7_3,hm4,hm3,hm2,hu1_getMem]
    rw [if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om)),
     if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om)),
     if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om)),
     if_neg (hne_s (by om) (by unfold pairA;om) (by unfold pairA;om))]
   intro a
   have hm6:u6.getMem a=u5.getMem a:=hu6_eq ▸ rfl
   rw [hm6,hm5,hm4,hm3,hm2,hu1_getMem]
  have hhi_eq:((W64 (hiBitsOf v c >>> k0) &&& 3#64) <<< 41) =
      Survive.Fold91.upperPair (if k0 < c then v k0 42 else 0) (if k0+1 < c then v (k0+1) 42 else 0):=by
   have hmask:(W64 (hiBitsOf v c >>> k0) &&& 3#64) =
       W64 ((hiBitsOf v c >>> k0) &&& 3):=by
    apply BVE
    simp only [BitVec.toNat_and,BVO]
    have h3:3 % 2 ^ 64=3:=by dc
    rw [h3,NML (lt_of_le_of_lt Nat.and_le_right (by dc)),
     show (hiBitsOf v c >>> k0) % 2 ^ 64 &&& 3=(hiBitsOf v c >>> k0) &&& 3 by
      apply Nat.eq_of_testBit_eq;intro b;simp only [Nat.testBit_and,Nat.testBit_mod_two_pow]
      by_cases hb:b < 64
      · simp [hb]
      · have:(3:Nat).testBit b=false:=Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide:3 < 2 ^ 64) (Nat.pow_le_pow_right (by dc) (by om)))
        simp [this]]
   rw [hmask]
   by_cases hkc:k0 < c
   · rw [if_pos hkc,hiBitsOf_pair2 v c k0 hkc]
     have h0:=nodeHiBit_lt2 (v k0 42)
     have h1:nodeHiBit (if k0+1 < c then v (k0+1) 42 else 0) =
         if k0+1 < c then nodeHiBit (v (k0+1) 42) else 0:=by
      split_ifs <;> rfl
     rw [Survive.Fold91.upperPair,h1]
     have hb1:(if k0+1 < c then nodeHiBit (v (k0+1) 42) else 0) < 2:=by
      split_ifs;exact nodeHiBit_lt2 _;dc
     generalize nodeHiBit (v k0 42)=x at h0 ⊢
     generalize (if k0+1 < c then nodeHiBit (v (k0+1) 42) else 0)=y at hb1 ⊢
     interval_cases x <;> interval_cases y <;> dc
   · rw [if_neg hkc,if_neg (by om)]
     have hzero:hiBitsOf v c >>> k0=0:=by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt ((hiBitsOf_lt v c).trans_le (Nat.pow_le_pow_right (by dc) (by om)))
     rw [hzero];dc
  have hthis_pair :
      u6.getMem (W64 (pairA p0)) =
       Survive.Fold91.upperPair (if k0 < c then v k0 42 else 0) (if k0+1 < c then v (k0+1) 42 else 0) /\
      Survive.Fold91.lowAt u6 (pairA p0+40) (if k0 < c then v k0 42 else 0) /\
      Survive.Fold91.lowAt u6 (pairA p0+56) (if k0+1 < c then v (k0+1) 42 else 0):=by
   have hs0:=hslots k0 (Nat.le_refl _) (by om)
   have hs1:=hslots (k0+1) (by om) (by om)
   refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
   · rw [hu6_mem,
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_pos rfl,hhi_eq]
   · rw [hu6_mem,
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_pos rfl];exact hs0.1
   · rw [hu6_mem,
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_pos rfl];exact hs0.2
   · rw [hu6_mem,
      if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
      if_pos rfl];exact hs1.1
   · rw [hu6_mem,if_pos rfl];exact hs1.2
  have htree1:∀ p < 10,u6.getMem (W64 (pairA p+16))=s.getMem (W64 (pairA p+16)):=by
   intro p hp
   rw [hu6_mem,
    if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
    if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
    if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
    if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)),
    if_neg (Survive.Fold91.ofNat_ne (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om))]
  have hm1:MemEqOutside [(pairA p0,pairA (p0+1))] s u6:=fun a ha => by
   have ha':=ha (pairA p0,pairA (p0+1)) (by simp)
   rw [hu6_mem]
   repeat rw [if_neg (by intro h;rw [h,BVN (by unfold pairA;om)] at ha';unfold pairA at ha';om)]
  have hr1:RegsPreserved [.x7,.x28,.x29,.x30,.x31] s u6:=fun r hr => by
   have r6:RegsPreserved [.x7,.x28,.x29,.x30] u5 u6:=fun r' hr' => hu6_eq ▸ SymState.regsPreserved rfl u5 _ r' hr'
   exact (r6 r (not_mem_sub (by dc) hr)).trans (hu5_all_rp r (not_mem_sub (by dc) hr))
  have hsub1_29:W64 (cnt+1)+18446744073709551615#64=W64 cnt:=bv_sub1 cnt
  have hu6_pc:u6.pc=if cnt=0 then RFC 41 else RFC 25:=by
   rw [hu6_eq]
   simp only [Result.toState,SPC,rfcPairNxt.res,E.eval,CmpOp.eval,BinOp.eval,
    hu5_x29,hsub1_29]
   by_cases h0:cnt=0
   · subst h0;rw [if_pos rfl];dc
   · rw [if_neg h0]
     have hne:(W64 cnt != 0#64)=true:=by
      simp only [bne_iff_ne,ne_eq];exact Survive.Fold91.ofNat_ne (by om) (by dc) h0
     rw [hne];dc
  cases cnt with
  | zero =>
   rw [if_pos rfl] at hu6_pc
   refine ⟨u6,hsteps1,hu6_pc,fun j hj => by obtain rfl:j=0:=(by om);simpa using hthis_pair,hr1,hm1,htree1⟩
  | succ m =>
   rw [if_neg (by om)] at hu6_pc
   have hu6_x28:u6.getReg .x28=W64 (0x1000+16*(k0+2)):=by
    rw [hu6_eq]
    simp only [Result.toState,SGR,rfcPairNxt.res,RegFile.get,E.eval,BinOp.eval,
     hu5_x28,bv_add32]
    exact congrArg (W64) (by om)
   have hu6_x7:u6.getReg .x7=W64 (pairA (p0+1)):=by
    rw [hu6_eq]
    simp only [Result.toState,SGR,rfcPairNxt.res,RegFile.get,E.eval,BinOp.eval,
     hu5_x7,bv_ofNat_add]
    exact congrArg (W64) (by unfold pairA;om)
   have hu6_x30:u6.getReg .x30=W64 (hiBitsOf v c >>> (k0+2)):=by
    rw [hu6_eq]
    simp only [Result.toState,SGR,rfcPairNxt.res,RegFile.get,E.eval,BinOp.eval,
     hu5_x30,show (2#64:Word).toNat % 64=2 from rfl]
    apply BVE
    simp only [BitVec.toNat_ushiftRight,BVO]
    have hlt_c:hiBitsOf v c < 2 ^ 64 :=
     (hiBitsOf_lt v c).trans_le (Nat.pow_le_pow_right (by dc) (by om))
    have hlt0:hiBitsOf v c >>> k0 < 2 ^ 64:=by
     rw [Nat.shiftRight_eq_div_pow]
     exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt_c
    have hlt2:hiBitsOf v c >>> (k0+2) < 2 ^ 64:=by
     rw [Nat.shiftRight_eq_div_pow]
     exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt_c
    rw [NML hlt0,NML hlt2,Nat.shiftRight_eq_div_pow,
     Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_add]
   have hu6_x29:u6.getReg .x29=W64 (m+1):=by
    rw [hu6_eq]
    simp only [Result.toState,SGR,rfcPairNxt.res,RegFile.get,E.eval,BinOp.eval,
     hu5_x29,hsub1_29]
   have hu6_slots:∀ k,k0+2 ≤ k -> k < k0+2+2*(m+1) ->
       Survive.Fold91.lowAt u6 (0x1610+16*k) (if k < c then v k 42 else 0):=by
    intro k hk1 hk2
    have hs:=hslots k (by om) (by om)
    have hke:∀ a:Nat,a < 0x2000 -> u6.getMem (W64 a)=s.getMem (W64 a):=fun a ha =>
     hm1 _ (by intro r hr;rcases (by simpa using hr:r=(pairA p0,pairA (p0+1))) with rfl
               rw [BVN (by om)];unfold pairA;om)
    exact ⟨(hke _ (by om)).trans hs.1,(hke _ (by om)).trans hs.2⟩
   obtain ⟨t,hsteps2,ht_pc,ht_pairs,hr2,hm2,htree2⟩ :=
    ih (p0+1) (k0+2) u6 (by om) (by om) (by om) hu6_pc hu6_x28 hu6_x7 hu6_x30 hu6_x29 hu6_slots
   refine ⟨t,SafeSteps.of_eq (hsteps1.trans hsteps2) (by om) (by om),ht_pc,?_,
    hr1.trans hr2 (fun _ h => h) (fun _ h => h),?_,fun p hp => (htree2 p hp).trans (htree1 p hp)⟩
   · intro j hj
     cases j with
     | zero =>
      have hkeep:∀ a:Nat,a < pairA (p0+1) -> t.getMem (W64 a)=u6.getMem (W64 a) :=
       fun a ha => hm2 _ (by intro r hr;rcases (by simpa using hr:r=(pairA (p0+1),pairA (p0+1+(m+1)))) with rfl
                             rw [BVN (by unfold pairA at ha;om)];om)
      simp only [Nat.add_zero,Nat.mul_zero]
      refine ⟨(hkeep _ (by unfold pairA;om)).trans hthis_pair.1,
       ⟨(hkeep _ (by unfold pairA;om)).trans hthis_pair.2.1.1,
        (hkeep _ (by unfold pairA;om)).trans hthis_pair.2.1.2⟩,
       ⟨(hkeep _ (by unfold pairA;om)).trans hthis_pair.2.2.1,
        (hkeep _ (by unfold pairA;om)).trans hthis_pair.2.2.2⟩⟩
     | succ j' =>
      have h:=ht_pairs j' (by om)
      have hp_eq:p0+1+j'=p0+(j'+1):=by om
      have hk_eq:k0+2+2*j'=k0+2*(j'+1):=by om
      simpa only [hp_eq,hk_eq] using h
   · intro a ha
     have ha':=ha (pairA p0,pairA (p0+(m+2))) (by simp)
     have ha1:a.toNat < pairA p0 \/ pairA (p0+1) ≤ a.toNat:=by unfold pairA at ha' ⊢;om
     have ha2:a.toNat < pairA (p0+1) \/ pairA (p0+1+(m+1)) ≤ a.toNat:=by unfold pairA at ha' ⊢;om
     rw [hm2 a (by intro r hr;rcases (by simpa using hr:r=(pairA (p0+1),pairA (p0+1+(m+1)))) with rfl;exact ha2),
         hm1 a (by intro r hr;rcases (by simpa using hr:r=(pairA p0,pairA (p0+1))) with rfl;exact ha1)]
private def stagedPairs (c:Nat):Nat :=
 if c < 13 then 0 else if c < 17 then 7 else if c < 19 then 9 else 10
private theorem row91_3_ix_staged :
    ∀ c,13 ≤ c -> c < 22 -> ∀ st < 42,
     let i:=(row91 3).ix c st
     i < stagedPairs c /\ (row91 3).left i < c /\ (¬ (row91 3).pad i -> (row91 3).left i+1 < c):=by
 decide +kernel
private theorem row91_3_pair_bounds :
    ∀ i < 10,
     ((i < 7 -> (row91 3).left i=2*i /\ ((row91 3).pad i <-> i=6)) /\
      (7 ≤ i -> i < 9 -> (row91 3).left i=13+2*(i - 7) /\ ¬ (row91 3).pad i) /\
      (i=9 -> (row91 3).left i=17 /\ ¬ (row91 3).pad i)):=by
 decide +kernel
private structure S54FoldBufs (c:Nat) (v:S54F.Table) (s:MachineState):Prop where
 ro:DataAt (paddedFoldTable (row91 3)) 0x3900 s
 z0ff8:s.getMem 0xff8#64=0#64
 treeWord:s.getMem 0x1008#64=0#64
 zeros:∀ i < 4,s.getMem (W64 (0x1020+8*i))=0#64
 trees:∀ i < 10,s.getMem (W64 (pairA i+16))=0#64
 staged:∀ i < stagedPairs c,Survive.Fold91.PairAt (row91 3) 0 c v i s
private theorem s54FoldBufs_keep {c:Nat} (hc:c < 22) {v:S54F.Table} {s t:MachineState}
    (hb:S54FoldBufs c v s)
    (hclean:∀ a:Word,(a.toNat < 0x1040 \/ 0x1060 ≤ a.toNat) ->
     (∀ st < 42,let src:=sourceAt (row91 3) c st
      a.toNat ≠ src /\ a.toNat ≠ src+16 /\ a.toNat ≠ src+24) ->
     t.getMem a=s.getMem a) :
    S54FoldBufs c v t:=by
 have hmb:=mem_bytes_val_ht
 have hix:∀ c',13 ≤ c' -> c' < 22 -> ∀ st' < 42,(row91 3).ix c' st' < 10:=by decide +kernel
 have hsrc_cases:∀ st < 42,sourceAt (row91 3) c st=0x1000 \/
     ∃ j < 10,sourceAt (row91 3) c st=pairA j+8:=by
  intro st hst
  unfold sourceAt
  split
  · exact .inl rfl
  next hge =>
   have hpl:(row91 3).plain=13:=rfl
   exact .inr ⟨(row91 3).ix c st,hix c (by om) hc st hst,rfl⟩
 have hkeep_nat:∀ a:Nat,a < MEMORY_BYTES ->
     (a < 0x1040 \/ 0x1060 ≤ a) ->
     (a ≠ 0x1000 /\ a ≠ 0x1010 /\ a ≠ 0x1018) ->
     (∀ j < 10,a ≠ pairA j+8 /\ a ≠ pairA j+24 /\ a ≠ pairA j+32) ->
     t.getMem (W64 a)=s.getMem (W64 a):=fun a hlt h1 h2 h3 => by
  apply hclean (W64 a)
  · rw [BVN (by om)];exact h1
  · intro st hst
    rw [BVN (by om)]
    rcases hsrc_cases st hst with hs | ⟨j,hj,hs⟩
    · rw [hs];exact h2
    · rw [hs];exact h3 j hj
 have hkeep_off:∀ a:Nat,a < MEMORY_BYTES ->
     (a < 0x1000 \/ (0x1060 ≤ a /\ a < 0x3600) \/ 0x38d0 ≤ a) ->
     t.getMem (W64 a)=s.getMem (W64 a):=fun a hlt hr =>
  hkeep_nat a hlt (by om) (by om) (fun j hj => by unfold pairA;om)
 have hkeep_pair:∀ i < 10,∀ off ∈ ([0,16,40,48,56,64]:List Nat),
     t.getMem (W64 (pairA i+off))=s.getMem (W64 (pairA i+off)):=by
  intro i hi off hoff
  have hoff':off=0 \/ off=16 \/ off=40 \/ off=48 \/ off=56 \/ off=64:=by simpa using hoff
  apply hkeep_nat (pairA i+off) (by unfold pairA;om) (by unfold pairA;om) (by unfold pairA;om)
  intro j hj;unfold pairA;om
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · exact dataAt_row91_3_keep hb.ro fun i hi => hkeep_off (0x3900+8*i) (by om) (by om)
 · exact (hkeep_off 0xff8 (by om) (by om)).trans hb.z0ff8
 · exact (hkeep_nat 0x1008 (by om) (by om) (by om) (fun j hj => by unfold pairA;om)).trans hb.treeWord
 · intro i hi
   exact (hkeep_nat (0x1020+8*i) (by om) (by om) (by om) (fun j hj => by unfold pairA;om)).trans (hb.zeros i hi)
 · intro i hi
   exact (hkeep_pair i hi 16 (by simp)).trans (hb.trees i hi)
 · intro i hi
   have hi10:i < 10:=by unfold stagedPairs at hi;split_ifs at hi <;> om
   have hp:=hb.staged i hi
   refine ⟨(hkeep_pair i hi10 16 (by simp)).trans hp.treeWord,
    fun h => ⟨(hkeep_pair i hi10 40 (by simp)).trans (hp.fst h).1,
              (hkeep_pair i hi10 48 (by simp)).trans (hp.fst h).2⟩,
    fun h => ⟨(hkeep_pair i hi10 56 (by simp)).trans (hp.snd h).1,
              (hkeep_pair i hi10 64 (by simp)).trans (hp.snd h).2⟩,
    fun h => (hkeep_pair i hi10 0 (by simp)).trans (hp.bits h)⟩
private theorem s54_upper_step_or (x y z:Node) :
    (upperPair y z ||| (W64 (nodeHiBit x) <<< 40)) =
     W64 (hiMaskOf [x,y,z]) <<< 40:=by
 have hm:hiMaskOf [x,y,z]=nodeHiBit x+2*nodeHiBit y+4*nodeHiBit z:=by
  simp [hiMaskOf];ring
 rw [hm,upperPair]
 have hx:=nodeHiBit_lt2 x;have hy:=nodeHiBit_lt2 y;have hz:=nodeHiBit_lt2 z
 generalize nodeHiBit x=a at *;generalize nodeHiBit y=b at *;generalize nodeHiBit z=d at *
 interval_cases a <;> interval_cases b <;> interval_cases d <;> dc
private theorem s54_rfc_walk_loop (lf c:Nat) (hlf:lf < 412) (hc:c < 22) (v:S54F.Table) :
    ∀ (n st:Nat) (x:Node) (s:MachineState),
     st+n=42 -> n > 0 ->
     s.pc=RFC 58 ->
     S54FoldBufs c v s ->
     s.getReg .x3=0x1000#64 ->
     s.getReg .x5=0#64 ->
     s.getReg .x7=1#64 <<< 33 ->
     s.getReg .x11=64#64 ->
     s.getReg .x12=ADDR_HOUT ->
     s.getReg .x13=packHdr0 0 KIND_F_HT 3 lf c st 0 ->
     s.getReg .x14=135#64 ->
     s.getReg .x16=W64 n ->
     s.getReg .x17=(if c < 13 then 0#64 else W64 (0x3900+(c - 13)*172+n*4)) ->
     NodeRegs s .x28 .x29 .x30 x ->
     SafeSimRun s54KgImage s ((row91 3).walkM (address 0 lf) v c n st x) (24*n)
      (fun t w k =>
       t.pc=RFC 82 /\
       NodeRegs t .x28 .x29 .x30 (w 42) /\
       S54FoldBufs c v t /\
       RegsPreserved [.x6,.x10,.x13,.x16,.x17,.x28,.x29,.x30,.x31] s t /\
       MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0)] s t /\
       Cost k (28*n) n):=by
 have hmb:=mem_bytes_val_ht;have hvl:=vm_lo_val_ht
 intro n
 induction n with
 | zero => intro _ _ _ _ h;om
 | succ m ih =>
  intro st x s hsum _ hpc hbuf hx3 hx5 hx7 hx11 hx12 hx13 hx14 hx16 hx17 hnode
  have hlo:∀ {a:Nat},a % 8=0 -> a+8 ≤ 0x4000 -> safeAccessValid (W64 a) 8=true :=
   fun h8 hhi => safeAccessValid_of_align8 h8 (by om) (.inl (by om))
  have hpre_step:∃ u2 k0,k0 ≤ 4 /\ SafeSteps s54KgImage s k0 k0 u2 /\
      u2.pc=RFC 62 /\
      u2.getReg .x10=W64 (sourceAt (row91 3) c st) /\
      u2.getReg .x17=(if c < 13 then 0#64 else W64 (0x3900+(c - 13)*172+m*4)) /\
      RegsPreserved [.x10,.x17] s u2 /\
      (∀ a,u2.getMem a=s.getMem a):=by
   have h1:=symRun_safe_sound rfcStepPre (CodeAt.sub codeAt_run_fold_chain 58 2 (by dc)) s hpc trivial
   set u1:=rfcStepPre.res.toState s
   have hr1:RegsPreserved [.x10] s u1:=SymState.regsPreserved rfl s _
   by_cases hc13:c < 13
   · rw [if_pos hc13] at hx17
     have hu1_pc:u1.pc=RFC 62:=by
      simp only [u1,Result.toState,SPC,rfcStepPre.res,E.eval,CmpOp.eval,hx17];rfl
     have hu1_x10:u1.getReg .x10=W64 (sourceAt (row91 3) c st):=by
      rw [sourceAt,if_pos (show c < (row91 3).plain from hc13)]
      simp only [u1,Result.toState,SGR,rfcStepPre.res,RegFile.get,E.eval,BinOp.eval,hx3]
     exact ⟨u1,2,by dc,SafeSteps.of_eq h1 (by dc) (by dc),hu1_pc,hu1_x10,
      by rw [if_pos hc13];exact (hr1 .x17 (by dc)).trans hx17,
      fun r hr => hr1 r (not_mem_sub (by dc) hr),fun _ => rfl⟩
   · rw [if_neg hc13] at hx17
     have h17_ne:W64 (0x3900+(c - 13)*172+(m+1)*4) ≠ 0#64 :=
      Survive.Fold91.ofNat_ne (by om) (by dc) (by om)
     have hu1_pc:u1.pc=RFC 60:=by
      simp only [u1,Result.toState,SPC,rfcStepPre.res,E.eval,CmpOp.eval,hx17,
       show (W64 (0x3900+(c - 13)*172+(m+1)*4) == 0#64)=false from beq_false_of_ne h17_ne]
      dc
     have hu1_x17:u1.getReg .x17=W64 (0x3900+(c - 13)*172+(m+1)*4) :=
      (hr1 .x17 (by dc)).trans hx17
     obtain ⟨hacc,hlhu,hdec⟩:=s54_fold_lhu hbuf.ro hc (by om) hsum
     have hcode60:CodeAt s54KgImage (RFC 60) [0x8d503#32] :=
      CodeAt.sub codeAt_run_fold_chain 60 1 (by dc)
     have hf60:fetch s54KgImage u1=some (.base (.LHU .x10 .x17 0#12)):=by
      rw [CodeAt.fetch_at hcode60 0 0x8d503#32 rfl u1 (hu1_pc.trans (BVZ _).symm)];rfl
     set u1b:=(u1.setReg .x10 (W64 (sourceAt (row91 3) c st))).setPC (RFC 61)
     have hs60:ordinaryStep u1 (.base (.LHU .x10 .x17 0#12))=some u1b:=by
      have hmem_v:memoryArgumentsValid u1 (.LHU .x10 .x17 0#12)=true:=by
       unfold memoryArgumentsValid
       simp only [memAccess,hu1_x17,show signExtend12 0#12=0#64 from rfl,BVZ]
       exact safeAccessValid_accessValid hacc
      simp only [ordinaryStep,hmem_v,↓reduceIte,execInstrBr,
       show signExtend12 0#12=0#64 from rfl,BVZ,hu1_x17]
      have hgh:u1.getHalfword (W64 (0x3900+(c - 13)*172+(m+1)*4)) =
          s.getHalfword (W64 (0x3900+(c - 13)*172+(m+1)*4)):=rfl
      rw [hgh,hlhu,hu1_pc,show RFC 60+4=RFC 61 from rfl]
     have hsafe60:SafeInstr u1 (.base (.LHU .x10 .x17 0#12)):=by
      simp only [SafeInstr,memAccess,hu1_x17,show signExtend12 0#12=0#64 from rfl,BVZ]
      exact safeAccessValid_safeWord hacc
     have hstep60:SafeSteps s54KgImage u1 1 1 u1b :=
      SafeSteps.step hf60 hs60 hsafe60 trivial (SafeSteps.refl _)
     have hstep61:=symRun_safe_sound rfcDec17 (CodeAt.sub codeAt_run_fold_chain 61 1 (by dc)) u1b rfl trivial
     set u2:=rfcDec17.res.toState u1b
     have hr60:RegsPreserved [.x10] u1 u1b :=
      setReg_regsPreserved (clob:=[.x10]) (rd:=.x10) (by dc) u1 _
     have hr61:RegsPreserved [.x17] u1b u2:=SymState.regsPreserved rfl u1b _
     refine ⟨u2,4,le_rfl,
      SafeSteps.of_eq ((h1.trans hstep60).trans hstep61)
       (by simp only [rfcStepPre.res,rfcDec17.res]) (by simp only [rfcStepPre.res,rfcDec17.res]),
      rfl,?_,?_,?_,fun _ => rfl⟩
     · exact (hr61 .x10 (by dc)).trans (by simp [u1b,MachineState.getReg,MachineState.setReg,MachineState.setPC,RegFile.get,RegFile.set])
     · rw [if_neg hc13]
       simp only [u2,Result.toState,SGR,rfcDec17.res,RegFile.get,E.eval,BinOp.eval,
        show u1b.getReg .x17=W64 (0x3900+(c - 13)*172+(m+1)*4) from
         (hr60 .x17 (by dc)).trans hu1_x17]
       exact hdec
     · exact fun r hr => (hr61 r (not_mem_sub (by dc) hr)).trans <|
        (hr60 r (not_mem_sub (by dc) hr)).trans (hr1 r (not_mem_sub (by dc) hr))
  obtain ⟨u2,k0,hk0,hsteps0,hu2_pc,hu2_x10,hu2_x17,hr0,hmem0⟩:=hpre_step
  let src:=sourceAt (row91 3) c st
  change u2.getReg .x10=W64 src at hu2_x10
  have hsrc_bd:(src=0x1000 \/ (∃ i < stagedPairs c,src=pairA i+8 /\ i < 10)) /\
      src % 8=0 /\ 0x1000 ≤ src /\ src+64 ≤ 0x38d0:=by
   by_cases hc13:c < 13
   · have hsrc0:src=0x1000:=by unfold src sourceAt;rw [if_pos (show c < (row91 3).plain from hc13)]
     refine ⟨.inl hsrc0,by om,by om,by omega⟩
   · have hix:=row91_3_ix_staged c (by om) hc st (by om)
     have hi10:(row91 3).ix c st < 10:=by have:=hix.1;unfold stagedPairs at this;split_ifs at this <;> om
     have hsrc_eq:src=pairA ((row91 3).ix c st)+8:=by
      unfold src sourceAt;rw [if_neg (show ¬ c < (row91 3).plain by exact hc13)]
     refine ⟨.inr ⟨(row91 3).ix c st,hix.1,hsrc_eq,hi10⟩,by rw [hsrc_eq];unfold pairA;om,
      by rw [hsrc_eq];unfold pairA;om,by rw [hsrc_eq];unfold pairA;omega⟩
  obtain ⟨hsrc_case,hsrc8,hsrc_lo,hsrc_hi⟩:=hsrc_bd
  have hsub8:W64 src+18446744073709551608#64=W64 (src - 8):=by
   have:W64 src=W64 (src - 8)+8#64:=by rw [bv_ofNat_add];exact congrArg (W64) (by om)
   rw [this,BitVec.add_assoc,show (8#64:Word)+18446744073709551608#64=0#64 from rfl,BVZ]
  have hadd16:W64 src+16#64=W64 (src+16):=bv_ofNat_add _ 16
  have hadd24:W64 src+24#64=W64 (src+24):=bv_ofNat_add _ 24
  have hst_run:=symRun_safe_sound rfcStepStore (CodeAt.sub codeAt_run_fold_chain 62 7 (by dc)) u2 hu2_pc (by
   simp only [Result.obligsSafe,rfcStepStore.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
    hu2_x10,hsub8,hadd16,hadd24,BVZ]
   exact ⟨hlo (by om) (by om),hlo (by om) (by om),hlo (by om) (by om),hlo (by om) (by om)⟩)
  set u3:=rfcStepStore.res.toState u2
  have hr_st:RegsPreserved [.x6,.x31] u2 u3:=SymState.regsPreserved rfl u2 _
  have hu3_pc:u3.pc=RFC 69:=rfl
  have hu3_hdr:u2.getMem (W64 (src - 8)) ||| (W64 (nodeHiBit x) <<< 40) |||
      packHdr0 0 KIND_F_HT 3 lf c st 0 =
      packHdr0 0 KIND_F_HT 3 lf c st (hiMaskOf (x :: siblings (row91 3) v c st)):=by
   rw [hmem0]
   by_cases hc13:c < 13
   · have hsrc0:src=0x1000:=by unfold src sourceAt;rw [if_pos (show c < (row91 3).plain from hc13)]
     rw [hsrc0,show W64 (0x1000 - 8)=0xff8#64 from rfl,hbuf.z0ff8,BitVec.zero_or,
      BitVec.or_comm,siblings,if_pos (show c < (row91 3).plain from hc13),
      show hiMaskOf [x]=nodeHiBit x by simp [hiMaskOf]]
     exact packHdr0_or_hiMask KIND_F_HT 3 lf c st (nodeHiBit x) (by have:=nodeHiBit_lt2 x;om)
   · have hix:=row91_3_ix_staged c (by om) hc st (by om)
     have hsrc_eq:src=pairA ((row91 3).ix c st)+8:=by
      unfold src sourceAt;rw [if_neg (show ¬ c < (row91 3).plain by exact hc13)]
     have hbits:=(hbuf.staged _ hix.1).bits hix.2.1
     have hright:(if (row91 3).left ((row91 3).ix c st)+1 < c then ((row91 3).pair v ((row91 3).ix c st)).2 else 0) =
         ((row91 3).pair v ((row91 3).ix c st)).2:=by
      split
      · rfl
      next hbad => rw [S54F.Row.pair,if_pos (by by_contra hp;exact hbad (hix.2.2 hp))]
     rw [hright] at hbits
     rw [hsrc_eq,show pairA ((row91 3).ix c st)+8 - 8=pairA ((row91 3).ix c st) by om,
      hbits,s54_upper_step_or,BitVec.or_comm,siblings,if_neg (show ¬ c < (row91 3).plain by exact hc13)]
     exact packHdr0_or_hiMask KIND_F_HT 3 lf c st _ (by
      have h1:=nodeHiBit_lt2 x;have h2:=nodeHiBit_lt2 ((row91 3).pair v ((row91 3).ix c st)).1
      have h3:=nodeHiBit_lt2 ((row91 3).pair v ((row91 3).ix c st)).2
      simp only [hiMaskOf,List.zipIdx,List.foldl];om)
  have hu3_mem:∀ a:Word,u3.getMem a =
      if a=W64 (src+24) then nodeLo1 x
      else if a=W64 (src+16) then nodeLo0 x
      else if a=W64 src then packHdr0 0 KIND_F_HT 3 lf c st (hiMaskOf (x :: siblings (row91 3) v c st))
      else s.getMem a:=fun a => by
   rw [hmem0] at hu3_hdr
   simp only [u3,Result.toState,SGM,rfcStepStore.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,BinOp.eval,hu2_x10,hsub8,hadd16,hadd24,BVZ,
    (hr0 .x13 (by dc)).trans hx13,
    (hr0 .x28 (by dc)).trans hnode.1,
    (hr0 .x29 (by dc)).trans hnode.2.1,
    (hr0 .x30 (by dc)).trans hnode.2.2,
    show (40#64:Word).toNat % 64=40 from rfl,hmem0,hu3_hdr]
  have hq_eq:hashInput u3=(row91 3).query (address 0 lf) v c st x:=by
   have htail:s.getMem (W64 (src+8))=0#64 /\
       ∀ j < 4,s.getMem (W64 (src+32+8*j)) =
        nodesPayloadWord (siblings (row91 3) v c st) j:=by
    unfold src sourceAt siblings
    by_cases hc13:c < 13
    · rw [if_pos (show c < (row91 3).plain from hc13),if_pos (show c < (row91 3).plain from hc13)]
      exact ⟨hbuf.treeWord,fun j hj => (hbuf.zeros j hj).trans (by interval_cases j <;> rfl)⟩
    · rw [if_neg (show ¬ c < (row91 3).plain by exact hc13),if_neg (show ¬ c < (row91 3).plain by exact hc13)]
      have hix:=row91_3_ix_staged c (by om) hc st (by om)
      have hp:=hbuf.staged _ hix.1
      obtain ⟨u0,u1⟩:=hp.fst hix.2.1
      obtain ⟨w0,w1⟩:=hp.snd (or_iff_not_imp_left.mpr hix.2.2)
      refine ⟨hp.treeWord,fun j hj => ?_⟩
      interval_cases j
      · exact u0
      · exact u1
      · exact w0
      · exact w1
   apply walk_query 3 (by om) ((hr_st .x10 (by dc)).trans hu2_x10)
    ((hr_st .x11 (by dc)).trans ((hr0 .x11 (by dc)).trans hx11))
   · rw [hu3_mem,
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),if_pos rfl]
     rfl
   · rw [hu3_mem,
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om))]
     exact htail.1
   · rw [hu3_mem,
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),if_pos rfl]
   · rw [hu3_mem,if_pos rfl]
   · intro j hj
     rw [hu3_mem,
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om))]
     exact htail.2 j hj
  have hu3_x5:u3.getReg .x5=0#64:=(hr_st .x5 (by dc)).trans ((hr0 .x5 (by dc)).trans hx5)
  have hu3_x10:u3.getReg .x10=W64 src:=(hr_st .x10 (by dc)).trans hu2_x10
  have hu3_x11:u3.getReg .x11=64#64:=(hr_st .x11 (by dc)).trans ((hr0 .x11 (by dc)).trans hx11)
  have hu3_x12:u3.getReg .x12=ADDR_HOUT:=(hr_st .x12 (by dc)).trans ((hr0 .x12 (by dc)).trans hx12)
  have hf69:fetch s54KgImage u3=some (.base .ECALL):=by
   have hcode69:CodeAt s54KgImage (RFC 69) [0x73#32]:=CodeAt.sub codeAt_run_fold_chain 69 1 (by dc)
   rw [CodeAt.fetch_at hcode69 0 0x73#32 rfl u3 (hu3_pc.trans (BVZ _).symm),decode_ecall]
  have hv69:hashArgumentsValid u3=true :=
   hashArgumentsValid_of u3 (W64 src) ADDR_HOUT 1 hu3_x10 hu3_x11 hu3_x12 le_rfl
    (by rw [BVN (by om)];om) (by rw [BVN (by om)];om)
    (by dc) (by dc)
  have hsafe69:SafeHash u3:=by
   refine ⟨?_,?_⟩
   · rw [hu3_x10,hu3_x11,BVN (by om)];exact .inl (by simp [VM_LO];om)
   · rw [hu3_x12];exact .inl (by dc)
  have hhash:=SafeSimRun.of_hash hf69 hu3_x5 hv69 hsafe69 hq_eq ⟨by rw [hu3_pc];dc,fun _ => hu3_x12⟩
  have hstep_run:SafeSimRun s54KgImage s (hQuery ((row91 3).query (address 0 lf) v c st x)) 24
      (fun u5 ans k1 =>
       u5.pc=(if m=0 then RFC 82 else RFC 58) /\
       NodeRegs u5 .x28 .x29 .x30 (chainNodeOf ans) /\
       S54FoldBufs c v u5 /\
       u5.getReg .x13=packHdr0 0 KIND_F_HT 3 lf c (st+1) 0 /\
       u5.getReg .x16=W64 m /\
       u5.getReg .x17=(if c < 13 then 0#64 else W64 (0x3900+(c - 13)*172+m*4)) /\
       RegsPreserved [.x6,.x10,.x13,.x16,.x17,.x28,.x29,.x30,.x31] s u5 /\
       MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0)] s u5 /\
       Cost k1 28 1):=by
   refine ((SafeSimRun.steps_then (hsteps0.trans hst_run) hhash).then_steps_var (M:=12) ?_).conseq
    (by simp only [rfcStepStore.res];om) (fun _ _ _ h _ => h)
   rintro u4 ans k1 ⟨c',⟨rfl,rfl⟩,_,rfl⟩ _
   have hu4_pc:(writeHash u3 ans).pc=RFC 70:=by rw [writeHash_pc,hu3_pc];dc
   have hu4_x12:(writeHash u3 ans).getReg .x12=ADDR_HOUT:=(writeHash_getReg _ _ _).trans hu3_x12
   have hpost:=symRun_safe_sound rfcStepPost (CodeAt.sub codeAt_run_fold_chain 70 12 (by dc)) (writeHash u3 ans) hu4_pc (by
    simp only [Result.obligsSafe,rfcStepPost.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hu4_x12,BVZ]
    exact ⟨by dc,by dc,by decide⟩)
   set u5:=rfcStepPost.res.toState (writeHash u3 ans)
   have hr_p:RegsPreserved [.x6,.x13,.x16,.x28,.x29,.x30] (writeHash u3 ans) u5:=SymState.regsPreserved rfl _ _
   have hr_all:RegsPreserved [.x6,.x10,.x13,.x16,.x17,.x28,.x29,.x30,.x31] s u5:=fun r hr =>
    (hr_p r (not_mem_sub (by dc) hr)).trans <|
     (writeHash_getReg _ _ _).trans <|
      (hr_st r (not_mem_sub (by dc) hr)).trans (hr0 r (not_mem_sub (by dc) hr))
   have hw:=writeHash_getMem_words u3 ans
   rw [hu3_x12] at hw
   obtain ⟨ce0,ce1,ce2⟩:=chainNodeOf_parts ans
   have hu4_x14:(writeHash u3 ans).getReg .x14=135#64 :=
    (writeHash_getReg _ _ _).trans ((hr_st .x14 (by dc)).trans ((hr0 .x14 (by dc)).trans hx14))
   have hu4_x13:(writeHash u3 ans).getReg .x13=packHdr0 0 KIND_F_HT 3 lf c st 0 :=
    (writeHash_getReg _ _ _).trans ((hr_st .x13 (by dc)).trans ((hr0 .x13 (by dc)).trans hx13))
   have hu4_x7:(writeHash u3 ans).getReg .x7=1#64 <<< 33 :=
    (writeHash_getReg _ _ _).trans ((hr_st .x7 (by dc)).trans ((hr0 .x7 (by dc)).trans hx7))
   have hu4_x16:(writeHash u3 ans).getReg .x16=W64 (m+1) :=
    (writeHash_getReg _ _ _).trans ((hr_st .x16 (by dc)).trans ((hr0 .x16 (by dc)).trans hx16))
   have hu5_node:NodeRegs u5 .x28 .x29 .x30 (chainNodeOf ans):=by
    refine ⟨?_,?_,?_⟩ <;>
     simp only [u5,Result.toState,SGR,rfcStepPost.res,RegFile.get,E.eval,BinOp.eval,
      Addr.eval,hu4_x12,hu4_x14,BVZ,hw.1,hw.2.1,hw.2.2.1]
    · exact ce0.symm
    · exact ce1.symm
    · exact ce2.symm
   have hu5_x13:u5.getReg .x13=packHdr0 0 KIND_F_HT 3 lf c (st+1) 0:=by
    simp only [u5,Result.toState,SGR,rfcStepPost.res,RegFile.get,E.eval,BinOp.eval,
     hu4_x13,hu4_x7]
    exact packHdr0_add_step KIND_F_HT 3 lf c st (by om)
   have hu5_x16:u5.getReg .x16=W64 m:=by
    simp only [u5,Result.toState,SGR,rfcStepPost.res,RegFile.get,E.eval,BinOp.eval,
     hu4_x16,bv_sub1]
   have hu5_pc:u5.pc=if m=0 then RFC 82 else RFC 58:=by
    simp only [u5,Result.toState,SPC,rfcStepPost.res,E.eval,CmpOp.eval,BinOp.eval,
     hu4_x16,bv_sub1]
    by_cases hm0:m=0
    · subst hm0;rw [if_pos rfl];dc
    · rw [if_neg hm0]
      have hne:(W64 m != 0#64)=true:=by
       simp only [bne_iff_ne,ne_eq];exact Survive.Fold91.ofNat_ne (by om) (by dc) hm0
      rw [hne];dc
   have hu5_mem_eq:∀ a:Word,u5.getMem a=(writeHash u3 ans).getMem a:=fun _ => rfl
   have hbuf5:S54FoldBufs c v u5:=s54FoldBufs_keep hc hbuf fun a h1 h2 => by
    rw [hu5_mem_eq,writeHash_getMem_ne u3 ans a
     (by rw [hu3_x12];intro h;rw [h] at h1;revert h1;dc)
     (by rw [hu3_x12];intro h;rw [h] at h1;revert h1;dc)
     (by rw [hu3_x12];intro h;rw [h] at h1;revert h1;dc)
     (by rw [hu3_x12];intro h;rw [h] at h1;revert h1;dc),hu3_mem]
    have hst:=h2 st (by om)
    dsimp only at hst
    rw [if_neg (fun h => hst.2.2 (by rw [h,BVN (by om)])),
        if_neg (fun h => hst.2.1 (by rw [h,BVN (by om)])),
        if_neg (fun h => hst.1 (by rw [h,BVN (by om)]))]
   have hm_out:MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0)] s u5:=fun a ha => by
    have ha1:a.toNat < 0x1000 \/ 0x1060 ≤ a.toNat:=ha (0x1000,0x1060) (by simp)
    have ha2:a.toNat < 0x3600 \/ 0x38d0 ≤ a.toNat:=ha (0x3600,0x38d0) (by simp)
    rw [hu5_mem_eq,writeHash_getMem_ne u3 ans a
     (by rw [hu3_x12];intro h;rw [h] at ha1;revert ha1;dc)
     (by rw [hu3_x12];intro h;rw [h] at ha1;revert ha1;dc)
     (by rw [hu3_x12];intro h;rw [h] at ha1;revert ha1;dc)
     (by rw [hu3_x12];intro h;rw [h] at ha1;revert ha1;dc),hu3_mem]
    rcases hsrc_case with hs0 | ⟨i,_,hsi,hi10⟩
    · repeat rw [if_neg (by intro h;rw [h,BVN (by om)] at ha1;om)]
    · repeat rw [if_neg (by intro h;rw [h,BVN (by om)] at ha2;unfold pairA at hsi;om)]
   have hq_blk:((row91 3).query (address 0 lf) v c st x).blocks=1:=by
    unfold S54F.Row.query;split <;> rfl
   refine ⟨12,rfcStepPost.res.cycles,u5,le_rfl,hpost,hu5_pc,hu5_node,hbuf5,hu5_x13,hu5_x16,
    (hr_p .x17 (by dc)).trans ((writeHash_getReg _ _ _).trans ((hr_st .x17 (by dc)).trans hu2_x17)),
    hr_all,hm_out,?_⟩
   simp only [Cost,ExecCost.add,hq_blk,show rfcStepStore.res.cycles=7 from rfl,
    show rfcStepPost.res.cycles=15 from rfl]
   om
  rw [S54F.Row.walkM]
  cases m with
  | zero =>
   refine (SafeSimRun.bind_flat (m₂:=0) hstep_run fun u5 ans c1 ⟨hpc5,hnode5,hbuf5,_,_,_,hr5,hm5,hcost5⟩ _ => ?_).conseq
    (by om) (fun _ _ _ h _ => h)
   rw [if_pos rfl] at hpc5
   rw [S54F.Row.walkM]
   have hret:=(SafeSimRun.of_steps_val (fun _:Nat => chainNodeOf ans) (SafeSteps.refl (image:=s54KgImage) u5)).map
    (fun w i => if i=st then x else w i)
   rw [map_eq_bind_pure_comp] at hret
   refine hret.conseq (by om) ?_
   rintro _ _ _ ⟨w,⟨rfl,rfl,rfl⟩,rfl⟩ _
   refine ⟨hpc5,by simpa only [show (42:Nat) ≠ st by om,↓reduceIte] using hnode5,hbuf5,hr5,hm5,?_⟩
   simpa only [ExecCost.add,Nat.add_zero] using hcost5
  | succ m' =>
   refine (SafeSimRun.bind_flat (m₂:=24*(m'+1)) hstep_run fun u5 ans c1 ⟨hpc5,hnode5,hbuf5,hx13_5,hx16_5,hx17_5,hr5,hm5,hcost5⟩ _ => ?_).conseq
    (by om) (fun _ _ _ h _ => h)
   rw [if_neg (by om)] at hpc5
   have hrec:=(ih (st+1) (chainNodeOf ans) u5 (by om) (by om) hpc5 hbuf5
    ((hr5 .x3 (by dc)).trans hx3) ((hr5 .x5 (by dc)).trans hx5)
    ((hr5 .x7 (by dc)).trans hx7) ((hr5 .x11 (by dc)).trans hx11)
    ((hr5 .x12 (by dc)).trans hx12) hx13_5 ((hr5 .x14 (by dc)).trans hx14)
    hx16_5 hx17_5 hnode5).map (fun w i => if i=st then x else w i)
   rw [map_eq_bind_pure_comp] at hrec
   refine hrec.conseq le_rfl ?_
   rintro t _ c2 ⟨w,⟨hpc',hnode',hbuf',hr',hm',hcost'⟩,rfl⟩ _
   refine ⟨hpc',by simpa only [show (42:Nat) ≠ st by om,↓reduceIte] using hnode',hbuf',
    hr5.trans hr' (fun _ h => h) (fun _ h => h),
    fun a ha => (hm' a ha).trans (hm5 a ha),
    ht_cost_mono (ht_cost_add hcost5 hcost') (by om) (by om)⟩
private theorem packHdr0_shr28 (lf c:Nat) (hlf:lf < 412) (hc:c < 22) :
    packHdr0 0 KIND_F_HT 3 lf c 0 0 >>> 28=W64 c:=by
 rw [← packHdr0_fHt 3 lf c (by dc) (by om) (by om)]
 apply BitVec.eq_of_getLsbD_eq;intro b
 simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ofNat]
 by_cases h28:28+b < 64
 · have hb:b < 64:=by om
   have h3:(3:Nat).testBit (28+b - 12)=false:=Nat.testBit_eq_false_of_lt (by
    have:2 ^ 16 ≤ 2 ^ (28+b - 12):=Nat.pow_le_pow_right (by dc) (by om);om)
   have hlf':lf.testBit (28+b - 16)=false:=Nat.testBit_eq_false_of_lt (by
    have:2 ^ 12 ≤ 2 ^ (28+b - 16):=Nat.pow_le_pow_right (by dc) (by om);om)
   simp only [h28,hb,decide_true,Bool.true_and,show ¬(28+b < 12) by om,show ¬(28+b < 16) by om,
    show ¬(28+b < 28) by om,decide_false,Bool.not_false,Bool.and_false,h3,hlf',
    Bool.false_or,Bool.or_false,Nat.add_sub_cancel_left,implies_true]
 · have hc':c.testBit b=false:=Nat.testBit_eq_false_of_lt (by
    have:2 ^ 36 ≤ 2 ^ b:=Nat.pow_le_pow_right (by dc) (by om);om)
   by_cases hb:b < 64 <;> simp [h28,hc',hb]
private theorem s54_run_fold_chain_safe (lf c:Nat) (hlf:lf < 412) (hc:c < 22)
    (v:S54F.Table) (x:Node) (s:MachineState)
    (hpc:s.pc=RFC 0)
    (hx3:s.getReg .x3=0x1000#64)
    (hnode:NodeRegs s .x10 .x11 .x12 x)
    (hx13:s.getReg .x13=packHdr0 0 KIND_F_HT 3 lf c 0 0)
    (hx24:s.getReg .x24=W64 (hiBitsOf v c))
    (hro:DataAt (paddedFoldTable (row91 3)) 0x3900 s)
    (hz0:s.getMem 0xff8#64=0#64)
    (htw:s.getMem 0x1008#64=0#64)
    (hzs:∀ i < 4,s.getMem (W64 (0x1020+8*i))=0#64)
    (htr:∀ i < 10,s.getMem (W64 (pairA i+16))=0#64)
    (hprev:∀ i < stagedPairs (c - 1),Survive.Fold91.PairAt (row91 3) 0 c v i s)
    (hslots:∀ k < c,lowAt s (0x1610+16*k) (v k 42))
    (hpad13:c=13 -> lowAt s (0x1610+16*13) 0) :
    SafeSimRun s54KgImage s ((row91 3).walkM (address 0 lf) v c 42 0 x) 1152
     (fun t w k =>
      t.pc=s.getReg .x1 &&& ~~~1#64 /\
      NodeRegs t .x10 .x11 .x12 (w 42) /\
      S54FoldBufs c v t /\
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x16,.x17,.x28,.x29,.x30,.x31] s t /\
      MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0)] s t /\
      Cost k 1330 42):=by
 have hmb:=mem_bytes_val_ht
 have hdisp:∃ u1 k0 cy0,k0 ≤ 130 /\ cy0 ≤ 135 /\ SafeSteps s54KgImage s k0 cy0 u1 /\
     u1.pc=RFC 49 /\
     S54FoldBufs c v u1 /\
     u1.getReg .x17=(if c < 13 then 0#64 else W64 (0x3900+(c - 13)*172+42*4)) /\
     RegsPreserved [.x5,.x7,.x17,.x28,.x29,.x30,.x31] s u1 /\
     MemEqOutside [(0x3600,0x38d0)] s u1:=by
  have hd0:=symRun_safe_sound rfcDisp0 (CodeAt.sub codeAt_run_fold_chain 0 3 (by dc)) s hpc trivial
  obtain ⟨d0,hd0_eq⟩:∃ u,u=rfcDisp0.res.toState s:=⟨_,rfl⟩
  rw [← hd0_eq] at hd0
  have hrd0:RegsPreserved [.x5,.x7] s d0:=fun r hr => hd0_eq ▸ SymState.regsPreserved rfl s _ r hr
  have hd0_x5:d0.getReg .x5=W64 c:=by
   rw [hd0_eq]
   simp only [Result.toState,SGR,rfcDisp0.res,RegFile.get,E.eval,BinOp.eval,hx13,
    show (28#64:Word).toNat % 64=28 from rfl]
   exact packHdr0_shr28 lf c hlf hc
  have hd0_x7:d0.getReg .x7=13#64:=hd0_eq ▸ rfl
  have hlt13_iff:(W64 c).ult 13#64=decide (c < 13):=by
   simp only [BitVec.ult,BVN (by om:c < 2 ^ 64),
    show (13#64:Word).toNat=13 from rfl]
  by_cases hc13:c < 13
  · have hd0_pc:d0.pc=RFC 48:=by
     rw [hd0_eq]
     simp only [Result.toState,SPC,rfcDisp0.res,E.eval,CmpOp.eval,BinOp.eval,hx13,
      show (28#64:Word).toNat % 64=28 from rfl,packHdr0_shr28 lf c hlf hc,hlt13_iff,
      decide_eq_true hc13]
     dc
    have hp0:=symRun_safe_sound rfcPtrLo (CodeAt.sub codeAt_run_fold_chain 48 1 (by dc)) d0 hd0_pc trivial
    set u1:=rfcPtrLo.res.toState d0
    have hr1:RegsPreserved [.x17] d0 u1:=SymState.regsPreserved rfl d0 _
    have hm_d0:∀ a,d0.getMem a=s.getMem a:=fun a => hd0_eq ▸ rfl
    refine ⟨u1,4,4,by dc,by dc,
     SafeSteps.of_eq (hd0.trans hp0) (by dc) (by dc),rfl,
     ⟨dataAt_row91_3_keep hro (fun i _ => hm_d0 _),(hm_d0 _).trans hz0,(hm_d0 _).trans htw,
      fun i hi => (hm_d0 _).trans (hzs i hi),fun i hi => (hm_d0 _).trans (htr i hi),
      fun i hi => by simp [stagedPairs,hc13] at hi⟩,
     by rw [if_pos hc13];rfl,
     hrd0.trans hr1 (by dc) (by dc),fun a _ => hm_d0 a⟩
  ·
   have hd0_pc:d0.pc=RFC 3:=by
    rw [hd0_eq]
    simp only [Result.toState,SPC,rfcDisp0.res,E.eval,CmpOp.eval,BinOp.eval,hx13,
     show (28#64:Word).toNat % 64=28 from rfl,packHdr0_shr28 lf c hlf hc,hlt13_iff,
     decide_eq_false hc13]
    dc
   have finish41:∀ (w:MachineState),w.pc=RFC 41 -> w.getReg .x5=W64 c ->
       ∃ u1,SafeSteps s54KgImage w 7 10 u1 /\ u1.pc=RFC 49 /\
        u1.getReg .x17=W64 (0x3900+(c - 13)*172+42*4) /\
        RegsPreserved [.x5,.x7,.x17] w u1 /\ (∀ a,u1.getMem a=w.getMem a):=by
    intro w hw_pc hw_x5
    have hph:=symRun_safe_sound rfcPtrHi (CodeAt.sub codeAt_run_fold_chain 41 7 (by dc)) w hw_pc trivial
    refine ⟨rfcPtrHi.res.toState w,SafeSteps.of_eq hph (by dc) (by dc),rfl,?_,
     SymState.regsPreserved rfl w _,fun _ => rfl⟩
    simp only [Result.toState,SGR,rfcPtrHi.res,RegFile.get,E.eval,BinOp.eval,hw_x5]
    have hsub13:W64 c+18446744073709551603#64=W64 (c - 13):=by
     have:W64 c=W64 (c - 13)+13#64:=by rw [bv_ofNat_add];exact congrArg (W64) (by om)
     rw [this,BitVec.add_assoc,show (13#64:Word)+18446744073709551603#64=0#64 from rfl,BVZ]
    rw [hsub13,show (172#64:Word)=W64 172 from rfl,← BitVec.ofNat_mul,
     show (14760#64:Word)=W64 14760 from rfl,bv_ofNat_add]
    exact congrArg (W64) (by om)
   have hbuf_of_stage:∀ (w:MachineState),
       MemEqOutside [(0x3600,0x38d0)] s w ->
       (∀ p < 10,w.getMem (W64 (pairA p+16))=0#64) ->
       (∀ i < stagedPairs c,Survive.Fold91.PairAt (row91 3) 0 c v i w) ->
       S54FoldBufs c v w:=fun w hmw htrw hstw =>
    ⟨dataAt_row91_3_keep hro fun i hi =>
       hmw _ (by intro r hr;rcases (by simpa using hr:r=(0x3600,0x38d0)) with rfl
                 rw [BVN (by om)];om),
     (hmw _ (by intro r hr;rcases (by simpa using hr:r=(0x3600,0x38d0)) with rfl;dc)).trans hz0,
     (hmw _ (by intro r hr;rcases (by simpa using hr:r=(0x3600,0x38d0)) with rfl;dc)).trans htw,
     fun i hi => (hmw _ (by intro r hr;rcases (by simpa using hr:r=(0x3600,0x38d0)) with rfl
                            rw [BVN (by om)];om)).trans (hzs i hi),
     htrw,hstw⟩
   have hd13:=symRun_safe_sound rfcDisp13 (CodeAt.sub codeAt_run_fold_chain 3 1 (by dc)) d0 hd0_pc trivial
   obtain ⟨d1,hd1_def⟩:∃ u,u=rfcDisp13.res.toState d0:=⟨_,rfl⟩
   rw [← hd1_def] at hd13
   have hd1_eq:∀ r,d1.getReg r=d0.getReg r:=fun r => hd1_def ▸ SymState.regsPreserved (clob:=[]) rfl d0 _ r (by simp)
   have hm_d0:∀ a,d0.getMem a=s.getMem a:=fun a => hd0_eq ▸ rfl
   have hm_d1:∀ a,d1.getMem a=s.getMem a:=fun a => by rw [hd1_def];exact hm_d0 a
   by_cases hceq13:c=13
   · subst hceq13
     have hd1_pc:d1.pc=RFC 4:=by
      rw [hd1_def]
      simp only [Result.toState,SPC,rfcDisp13.res,E.eval,CmpOp.eval,hd0_x5,hd0_x7];dc
     have hs13:=symRun_safe_sound rfcSet13 (CodeAt.sub codeAt_run_fold_chain 4 6 (by dc)) d1 hd1_pc trivial
     obtain ⟨d2,hd2_def⟩:∃ u,u=rfcSet13.res.toState d1:=⟨_,rfl⟩
     rw [← hd2_def] at hs13
     have hrs13:RegsPreserved [.x7,.x28,.x29,.x30] d1 d2:=fun r hr => hd2_def ▸ SymState.regsPreserved rfl d1 _ r hr
     have hm_d2:∀ a,d2.getMem a=s.getMem a:=fun a => by rw [hd2_def];exact hm_d1 a
     obtain ⟨d3,hst3,hd3_pc,hd3_pairs,hr3,hm3,htr3⟩ :=
      s54_rfc_stage_pairs v 13 (by dc) 7 0 0 d2 (by dc) (by dc) (by dc) (hd2_def ▸ rfl)
       (by rw [hd2_def];simp only [Result.toState,SGR,rfcSet13.res,RegFile.get,E.eval,BinOp.eval,
             hd1_eq,(hrd0 .x3 (by dc)).trans hx3])
       (by rw [hd2_def];simp only [Result.toState,SGR,rfcSet13.res,RegFile.get,E.eval,BinOp.eval];dc)
       (by rw [hd2_def];simp only [Result.toState,SGR,rfcSet13.res,RegFile.get,E.eval,BinOp.eval,
             hd1_eq,(hrd0 .x24 (by dc)).trans hx24,Nat.shiftRight_zero,BVZ])
       (by rw [hd2_def];simp only [Result.toState,SGR,rfcSet13.res,RegFile.get,E.eval,BinOp.eval])
       (fun k _ hk2 => by
        by_cases hk13:k < 13
        · rw [if_pos hk13];exact ⟨(hm_d2 _).trans (hslots k hk13).1,(hm_d2 _).trans (hslots k hk13).2⟩
        · obtain rfl:k=13:=by om
          rw [if_neg (by dc)];exact ⟨(hm_d2 _).trans (hpad13 rfl).1,(hm_d2 _).trans (hpad13 rfl).2⟩)
     obtain ⟨u1,hph,hu1_pc,hu1_x17,hrph,hmph⟩ :=
      finish41 d3 hd3_pc ((hr3 .x5 (by dc)).trans ((hrs13 .x5 (by dc)).trans ((hd1_eq .x5).trans hd0_x5)))
     have hmw:MemEqOutside [(0x3600,0x38d0)] s u1:=fun a ha => by
      rw [hmph a,← hm_d2 a]
      apply hm3 a;intro r hr;rcases (by simpa using hr:r=(pairA 0,pairA 7)) with rfl
      have ha':=ha (0x3600,0x38d0) (by simp);unfold pairA;om
     refine ⟨u1,129,132,by dc,by dc,
      SafeSteps.of_eq ((((hd0.trans hd13).trans hs13).trans hst3).trans hph)
       (by simp only [rfcDisp0.res,rfcDisp13.res,rfcSet13.res])
       (by simp only [rfcDisp0.res,rfcDisp13.res,rfcSet13.res]),
      hu1_pc,hbuf_of_stage u1 hmw (fun p hp => (hmph _).trans ((htr3 p hp).trans ((hm_d2 _).trans (htr p hp)))) (fun i hi => by
       have hi7:i < 7:=hi
       have hp_b:=(row91_3_pair_bounds i (by om)).1 hi7
       have hpr:=hd3_pairs i hi7
       simp only [Nat.zero_add] at hpr
       have hpair_eq:(row91 3).pair v i=(v (2*i) 42,if i=6 then 0 else v (2*i+1) 42):=by
        unfold S54F.Row.pair S54F.Row.endAt
        rw [hp_b.1]
        by_cases h6:i=6
        · rw [if_pos (hp_b.2.mpr h6),if_pos h6];rfl
        · rw [if_neg (mt hp_b.2.mp h6),if_neg h6];rfl
       refine ⟨(hmph _).trans ((htr3 i (by om)).trans ((hm_d2 _).trans (htr i (by om)))),
        fun _ => by rw [hpair_eq];exact ⟨(hmph _).trans (by simpa [show 2*i < 13 by om] using hpr.2.1.1),
                                           (hmph _).trans (by simpa [show 2*i < 13 by om] using hpr.2.1.2)⟩,
        fun _ => by
         rw [hpair_eq]
         by_cases h6:i=6
         · subst h6;exact ⟨(hmph _).trans (by simpa using hpr.2.2.1),(hmph _).trans (by simpa using hpr.2.2.2)⟩
         · have hlt:2*i+1 < 13:=by om
           exact ⟨(hmph _).trans (by simpa [h6,hlt] using hpr.2.2.1),
                  (hmph _).trans (by simpa [h6,hlt] using hpr.2.2.2)⟩,
        fun _ => by
         rw [hpair_eq,hp_b.1,hmph]
         by_cases h6:i=6
         · subst h6;simpa using hpr.1
         · have hlt:2*i+1 < 13:=by om
           simpa [h6,hlt,show 2*i < 13 by om] using hpr.1⟩),
      by rw [if_neg hc13];exact hu1_x17,
      fun r hr => (hrph r (not_mem_sub (by dc) hr)).trans <|
       (hr3 r (not_mem_sub (by dc) hr)).trans <|
       (hrs13 r (not_mem_sub (by dc) hr)).trans <|
       (hd1_eq r).trans (hrd0 r (not_mem_sub (by dc) hr)),
      hmw⟩
   ·
    have hd1_pc:d1.pc=RFC 10:=by
     rw [hd1_def]
     simp only [Result.toState,SPC,rfcDisp13.res,E.eval,CmpOp.eval,hd0_x5,hd0_x7,
      show (W64 c != 13#64)=true from bne_iff_ne.mpr (Survive.Fold91.ofNat_ne (by om) (by dc) hceq13)]
     dc
    have hd17:=symRun_safe_sound rfcDisp17 (CodeAt.sub codeAt_run_fold_chain 10 2 (by dc)) d1 hd1_pc trivial
    obtain ⟨d2,hd2_def⟩:∃ u,u=rfcDisp17.res.toState d1:=⟨_,rfl⟩
    rw [← hd2_def] at hd17
    have hrd17:RegsPreserved [.x7] d1 d2:=fun r hr => hd2_def ▸ SymState.regsPreserved rfl d1 _ r hr
    have hm_d2:∀ a,d2.getMem a=s.getMem a:=fun a => by rw [hd2_def];exact hm_d1 a
    by_cases hceq17:c=17
    · subst hceq17
      have hd2_pc:d2.pc=RFC 12:=by
       rw [hd2_def]
       simp only [Result.toState,SPC,rfcDisp17.res,E.eval,CmpOp.eval,hd1_eq,hd0_x5];dc
      have hs17:=symRun_safe_sound rfcSet17 (CodeAt.sub codeAt_run_fold_chain 12 6 (by dc)) d2 hd2_pc trivial
      obtain ⟨d3,hd3_def⟩:∃ u,u=rfcSet17.res.toState d2:=⟨_,rfl⟩
      rw [← hd3_def] at hs17
      have hrs17:RegsPreserved [.x7,.x28,.x29,.x30] d2 d3:=fun r hr => hd3_def ▸ SymState.regsPreserved rfl d2 _ r hr
      have hm_d3:∀ a,d3.getMem a=s.getMem a:=fun a => by rw [hd3_def];exact hm_d2 a
      have hd2_x24:d2.getReg .x24=W64 (hiBitsOf v 17) :=
       (hrd17 .x24 (by dc)).trans ((hd1_eq .x24).trans ((hrd0 .x24 (by dc)).trans hx24))
      have hshr13:W64 (hiBitsOf v 17) >>> (13#64:Word).toNat=W64 (hiBitsOf v 17 >>> 13):=by
       apply BVE
       have hlt17:hiBitsOf v 17 < 2 ^ 64:=(hiBitsOf_lt v 17).trans (by dc)
       have hlt_s:hiBitsOf v 17 >>> 13 < 2 ^ 64:=by
        rw [Nat.shiftRight_eq_div_pow];exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt17
       simp only [BitVec.toNat_ushiftRight,BVO,NML hlt17,NML hlt_s]
      obtain ⟨d4,hst4,hd4_pc,hd4_pairs,hr4,hm4,htr4⟩ :=
       s54_rfc_stage_pairs v 17 (by dc) 2 7 13 d3 (by dc) (by dc) (by dc) (hd3_def ▸ rfl)
        (by rw [hd3_def];simp only [Result.toState,SGR,rfcSet17.res,RegFile.get,E.eval,BinOp.eval,
              (hrd17 .x3 (by dc)).trans ((hd1_eq .x3).trans ((hrd0 .x3 (by dc)).trans hx3))];dc)
        (by rw [hd3_def];simp only [Result.toState,SGR,rfcSet17.res,RegFile.get,E.eval,BinOp.eval];dc)
        (by rw [hd3_def];simp only [Result.toState,SGR,rfcSet17.res,RegFile.get,E.eval,BinOp.eval,
              hd2_x24,show (13#64:Word).toNat % 64=13 from rfl];exact hshr13)
        (by rw [hd3_def];simp only [Result.toState,SGR,rfcSet17.res,RegFile.get,E.eval,BinOp.eval])
        (fun k _ hk2 => by rw [if_pos (by om)];exact ⟨(hm_d3 _).trans (hslots k (by om)).1,(hm_d3 _).trans (hslots k (by om)).2⟩)
      obtain ⟨u1,hph,hu1_pc,hu1_x17,hrph,hmph⟩ :=
       finish41 d4 hd4_pc ((hr4 .x5 (by dc)).trans ((hrs17 .x5 (by dc)).trans ((hrd17 .x5 (by dc)).trans ((hd1_eq .x5).trans hd0_x5))))
      have hmw:MemEqOutside [(0x3600,0x38d0)] s u1:=fun a ha => by
       rw [hmph a,← hm_d3 a];apply hm4 a;intro r hr;rcases (by simpa using hr:r=(pairA 7,pairA 9)) with rfl
       have ha':=ha (0x3600,0x38d0) (by simp);unfold pairA;om
      refine ⟨u1,51,54,by dc,by dc,
       SafeSteps.of_eq (((((hd0.trans hd13).trans hd17).trans hs17).trans hst4).trans hph)
        (by simp only [rfcDisp0.res,rfcDisp13.res,rfcDisp17.res,rfcSet17.res])
        (by simp only [rfcDisp0.res,rfcDisp13.res,rfcDisp17.res,rfcSet17.res]),
       hu1_pc,hbuf_of_stage u1 hmw (fun p hp => (hmph _).trans ((htr4 p hp).trans ((hm_d3 _).trans (htr p hp)))) (fun i hi => by
        have hi9:i < 9:=hi
        by_cases hi7:i < 7
        · have hp:=hprev i hi7
          have hkeep_i:∀ off < 72,u1.getMem (W64 (pairA i+off))=s.getMem (W64 (pairA i+off)) :=
           fun off hoff => (hmph _).trans ((hm4 _ (by intro r hr;rcases (by simpa using hr:r=(pairA 7,pairA 9)) with rfl;rw [BVN (by unfold pairA;om)];unfold pairA;om)).trans (hm_d3 _))
          exact ⟨(hkeep_i 16 (by dc)).trans hp.treeWord,
           fun h => ⟨(hkeep_i 40 (by dc)).trans (hp.fst h).1,(hkeep_i 48 (by dc)).trans (hp.fst h).2⟩,
           fun h => ⟨(hkeep_i 56 (by dc)).trans (hp.snd h).1,(hkeep_i 64 (by dc)).trans (hp.snd h).2⟩,
           fun h => (hkeep_i 0 (by dc)).trans (hp.bits h)⟩
        · have hp_b:=(row91_3_pair_bounds i (by om)).2.1 (by om) hi9
          have hpr:=hd4_pairs (i - 7) (by om)
          rw [show 7+(i - 7)=i by om] at hpr
          have hpair_eq:(row91 3).pair v i=(v (13+2*(i - 7)) 42,v (13+2*(i - 7)+1) 42):=by
           unfold S54F.Row.pair S54F.Row.endAt;rw [hp_b.1,if_neg hp_b.2];rfl
          refine ⟨(hmph _).trans ((htr4 i (by om)).trans ((hm_d3 _).trans (htr i (by om)))),
           fun _ => by rw [hpair_eq];exact ⟨(hmph _).trans (by simpa [show 13+2*(i - 7) < 17 by om] using hpr.2.1.1),
                                              (hmph _).trans (by simpa [show 13+2*(i - 7) < 17 by om] using hpr.2.1.2)⟩,
           fun _ => by rw [hpair_eq];exact ⟨(hmph _).trans (by simpa [show 13+2*(i - 7)+1 < 17 by om] using hpr.2.2.1),
                                              (hmph _).trans (by simpa [show 13+2*(i - 7)+1 < 17 by om] using hpr.2.2.2)⟩,
           fun _ => by rw [hpair_eq,hp_b.1,hmph];simpa [show 13+2*(i - 7) < 17 by om,show 13+2*(i - 7)+1 < 17 by om] using hpr.1⟩),
       by rw [if_neg hc13];exact hu1_x17,
       fun r hr => (hrph r (not_mem_sub (by dc) hr)).trans <|
        (hr4 r (not_mem_sub (by dc) hr)).trans <|
        (hrs17 r (not_mem_sub (by dc) hr)).trans <|
        (hrd17 r (not_mem_sub (by dc) hr)).trans <|
        (hd1_eq r).trans (hrd0 r (not_mem_sub (by dc) hr)),
       hmw⟩
    ·
     have hd2_pc:d2.pc=RFC 18:=by
      rw [hd2_def]
      simp only [Result.toState,SPC,rfcDisp17.res,E.eval,CmpOp.eval,hd1_eq,hd0_x5,
       show (W64 c != 17#64)=true from bne_iff_ne.mpr (Survive.Fold91.ofNat_ne (by om) (by dc) hceq17)]
      dc
     have hd19:=symRun_safe_sound rfcDisp19 (CodeAt.sub codeAt_run_fold_chain 18 2 (by dc)) d2 hd2_pc trivial
     obtain ⟨d3,hd3_def⟩:∃ u,u=rfcDisp19.res.toState d2:=⟨_,rfl⟩
     rw [← hd3_def] at hd19
     have hrd19:RegsPreserved [.x7] d2 d3:=fun r hr => hd3_def ▸ SymState.regsPreserved rfl d2 _ r hr
     have hm_d3:∀ a,d3.getMem a=s.getMem a:=fun a => by rw [hd3_def];exact hm_d2 a
     by_cases hceq19:c=19
     · subst hceq19
       have hd3_pc:d3.pc=RFC 20:=by
        rw [hd3_def]
        simp only [Result.toState,SPC,rfcDisp19.res,E.eval,CmpOp.eval,
         (hrd17 .x5 (by dc)).trans ((hd1_eq .x5).trans hd0_x5)];dc
       have hs19:=symRun_safe_sound rfcSet19 (CodeAt.sub codeAt_run_fold_chain 20 5 (by dc)) d3 hd3_pc trivial
       obtain ⟨d4,hd4_def⟩:∃ u,u=rfcSet19.res.toState d3:=⟨_,rfl⟩
       rw [← hd4_def] at hs19
       have hrs19:RegsPreserved [.x7,.x28,.x29,.x30] d3 d4:=fun r hr => hd4_def ▸ SymState.regsPreserved rfl d3 _ r hr
       have hm_d4:∀ a,d4.getMem a=s.getMem a:=fun a => by rw [hd4_def];exact hm_d3 a
       have hd3_x24:d3.getReg .x24=W64 (hiBitsOf v 19) :=
        (hrd19 .x24 (by dc)).trans ((hrd17 .x24 (by dc)).trans ((hd1_eq .x24).trans ((hrd0 .x24 (by dc)).trans hx24)))
       have hshr17:W64 (hiBitsOf v 19) >>> (17#64:Word).toNat=W64 (hiBitsOf v 19 >>> 17):=by
        apply BVE
        have hlt19:hiBitsOf v 19 < 2 ^ 64:=(hiBitsOf_lt v 19).trans (by dc)
        have hlt_s:hiBitsOf v 19 >>> 17 < 2 ^ 64:=by
         rw [Nat.shiftRight_eq_div_pow];exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt19
        simp only [BitVec.toNat_ushiftRight,BVO,NML hlt19,NML hlt_s]
       obtain ⟨d5,hst5,hd5_pc,hd5_pairs,hr5,hm5,htr5⟩ :=
        s54_rfc_stage_pairs v 19 (by dc) 1 9 17 d4 (by dc) (by dc) (by dc) (hd4_def ▸ rfl)
         (by rw [hd4_def];simp only [Result.toState,SGR,rfcSet19.res,RegFile.get,E.eval,BinOp.eval,
               (hrd19 .x3 (by dc)).trans ((hrd17 .x3 (by dc)).trans ((hd1_eq .x3).trans ((hrd0 .x3 (by dc)).trans hx3)))];dc)
         (by rw [hd4_def];simp only [Result.toState,SGR,rfcSet19.res,RegFile.get,E.eval,BinOp.eval];dc)
         (by rw [hd4_def];simp only [Result.toState,SGR,rfcSet19.res,RegFile.get,E.eval,BinOp.eval,
               hd3_x24,show (17#64:Word).toNat % 64=17 from rfl];exact hshr17)
         (by rw [hd4_def];simp only [Result.toState,SGR,rfcSet19.res,RegFile.get,E.eval,BinOp.eval])
         (fun k _ hk2 => by rw [if_pos (by om)];exact ⟨(hm_d4 _).trans (hslots k (by om)).1,(hm_d4 _).trans (hslots k (by om)).2⟩)
       obtain ⟨u1,hph,hu1_pc,hu1_x17,hrph,hmph⟩ :=
        finish41 d5 hd5_pc ((hr5 .x5 (by dc)).trans ((hrs19 .x5 (by dc)).trans ((hrd19 .x5 (by dc)).trans ((hrd17 .x5 (by dc)).trans ((hd1_eq .x5).trans hd0_x5)))))
       have hmw:MemEqOutside [(0x3600,0x38d0)] s u1:=fun a ha => by
        rw [hmph a,← hm_d4 a];apply hm5 a;intro r hr;rcases (by simpa using hr:r=(pairA 9,pairA 10)) with rfl
        have ha':=ha (0x3600,0x38d0) (by simp);unfold pairA;om
       refine ⟨u1,36,39,by dc,by dc,
        SafeSteps.of_eq ((((((hd0.trans hd13).trans hd17).trans hd19).trans hs19).trans hst5).trans hph)
         (by simp only [rfcDisp0.res,rfcDisp13.res,rfcDisp17.res,rfcDisp19.res,rfcSet19.res])
         (by simp only [rfcDisp0.res,rfcDisp13.res,rfcDisp17.res,rfcDisp19.res,rfcSet19.res]),
        hu1_pc,hbuf_of_stage u1 hmw (fun p hp => (hmph _).trans ((htr5 p hp).trans ((hm_d4 _).trans (htr p hp)))) (fun i hi => by
         have hi10:i < 10:=hi
         by_cases hi9:i < 9
         · have hp:=hprev i hi9
           have hkeep_i:∀ off < 72,u1.getMem (W64 (pairA i+off))=s.getMem (W64 (pairA i+off)) :=
            fun off hoff => (hmph _).trans ((hm5 _ (by intro r hr;rcases (by simpa using hr:r=(pairA 9,pairA 10)) with rfl;rw [BVN (by unfold pairA;om)];unfold pairA;om)).trans (hm_d4 _))
           exact ⟨(hkeep_i 16 (by dc)).trans hp.treeWord,
            fun h => ⟨(hkeep_i 40 (by dc)).trans (hp.fst h).1,(hkeep_i 48 (by dc)).trans (hp.fst h).2⟩,
            fun h => ⟨(hkeep_i 56 (by dc)).trans (hp.snd h).1,(hkeep_i 64 (by dc)).trans (hp.snd h).2⟩,
            fun h => (hkeep_i 0 (by dc)).trans (hp.bits h)⟩
         · obtain rfl:i=9:=by om
           have hp_b:=(row91_3_pair_bounds 9 (by dc)).2.2 rfl
           have hpr:=hd5_pairs 0 (by dc)
           simp only [Nat.add_zero,Nat.mul_zero] at hpr
           have hpair_eq:(row91 3).pair v 9=(v 17 42,v 18 42):=by
            unfold S54F.Row.pair S54F.Row.endAt;rw [hp_b.1,if_neg hp_b.2];rfl
           refine ⟨(hmph _).trans ((htr5 9 (by dc)).trans ((hm_d4 _).trans (htr 9 (by dc)))),
            fun _ => by rw [hpair_eq];exact ⟨(hmph _).trans (by simpa using hpr.2.1.1),(hmph _).trans (by simpa using hpr.2.1.2)⟩,
            fun _ => by rw [hpair_eq];exact ⟨(hmph _).trans (by simpa using hpr.2.2.1),(hmph _).trans (by simpa using hpr.2.2.2)⟩,
            fun _ => by rw [hpair_eq,hp_b.1,hmph];simpa using hpr.1⟩),
        by rw [if_neg hc13];exact hu1_x17,
        fun r hr => (hrph r (not_mem_sub (by dc) hr)).trans <|
         (hr5 r (not_mem_sub (by dc) hr)).trans <|
         (hrs19 r (not_mem_sub (by dc) hr)).trans <|
         (hrd19 r (not_mem_sub (by dc) hr)).trans <|
         (hrd17 r (not_mem_sub (by dc) hr)).trans <|
         (hd1_eq r).trans (hrd0 r (not_mem_sub (by dc) hr)),
        hmw⟩
     ·
      have hd3_pc:d3.pc=RFC 41:=by
       rw [hd3_def]
       simp only [Result.toState,SPC,rfcDisp19.res,E.eval,CmpOp.eval,
        (hrd17 .x5 (by dc)).trans ((hd1_eq .x5).trans hd0_x5),
        show (W64 c != 19#64)=true from bne_iff_ne.mpr (Survive.Fold91.ofNat_ne (by om) (by dc) hceq19)]
       dc
      obtain ⟨u1,hph,hu1_pc,hu1_x17,hrph,hmph⟩ :=
       finish41 d3 hd3_pc ((hrd19 .x5 (by dc)).trans ((hrd17 .x5 (by dc)).trans ((hd1_eq .x5).trans hd0_x5)))
      have hst_eq:stagedPairs c=stagedPairs (c - 1):=by
       unfold stagedPairs;split_ifs <;> om
      have hmw_u1:∀ a,u1.getMem a=s.getMem a:=fun a => (hmph a).trans (hm_d3 a)
      refine ⟨u1,15,18,by dc,by dc,
       SafeSteps.of_eq ((((hd0.trans hd13).trans hd17).trans hd19).trans hph)
        (by simp only [rfcDisp0.res,rfcDisp13.res,rfcDisp17.res,rfcDisp19.res])
        (by simp only [rfcDisp0.res,rfcDisp13.res,rfcDisp17.res,rfcDisp19.res]),
       hu1_pc,hbuf_of_stage u1 (fun a _ => hmw_u1 a) (fun p hp => (hmw_u1 _).trans (htr p hp))
        (fun i hi => by
         rw [hst_eq] at hi;have hp:=hprev i hi
         exact ⟨(hmw_u1 _).trans hp.treeWord,
          fun h => ⟨(hmw_u1 _).trans (hp.fst h).1,(hmw_u1 _).trans (hp.fst h).2⟩,
          fun h => ⟨(hmw_u1 _).trans (hp.snd h).1,(hmw_u1 _).trans (hp.snd h).2⟩,
          fun h => (hmw_u1 _).trans (hp.bits h)⟩),
       by rw [if_neg hc13];exact hu1_x17,
       fun r hr => (hrph r (not_mem_sub (by dc) hr)).trans <|
        (hrd19 r (not_mem_sub (by dc) hr)).trans <|
        (hrd17 r (not_mem_sub (by dc) hr)).trans <|
        (hd1_eq r).trans (hrd0 r (not_mem_sub (by dc) hr)),
       fun a _ => hmw_u1 a⟩
 obtain ⟨u1,k0,cy0,hk0,hcy0,hsteps0,hu1_pc,hbuf1,hu1_x17,hr0,hm0⟩:=hdisp
 have hli:=symRun_safe_sound rfcLoopInit (CodeAt.sub codeAt_run_fold_chain 49 9 (by dc)) u1 hu1_pc trivial
 set u2:=rfcLoopInit.res.toState u1
 have hr_li:RegsPreserved [.x5,.x7,.x11,.x12,.x14,.x16,.x28,.x29,.x30] u1 u2:=SymState.regsPreserved rfl u1 _
 have hu2_x3:u2.getReg .x3=0x1000#64:=(hr_li .x3 (by dc)).trans ((hr0 .x3 (by dc)).trans hx3)
 have hu2_x12:u2.getReg .x12=ADDR_HOUT:=by
  simp only [u2,Result.toState,SGR,rfcLoopInit.res,RegFile.get,E.eval,BinOp.eval,
   (hr0 .x3 (by dc)).trans hx3];dc
 have hu2_node:NodeRegs u2 .x28 .x29 .x30 x:=by
  refine ⟨?_,?_,?_⟩ <;>
   simp only [u2,Result.toState,SGR,rfcLoopInit.res,RegFile.get,E.eval,BinOp.eval,
    (hr0 .x10 (by dc)).trans hnode.1,(hr0 .x11 (by dc)).trans hnode.2.1,
    (hr0 .x12 (by dc)).trans hnode.2.2,BVZ]
 have hwalk:=s54_rfc_walk_loop lf c hlf hc v 42 0 x u2 (by dc) (by dc) rfl
  (s54FoldBufs_keep hc hbuf1 fun _ _ _ => rfl)
  hu2_x3 rfl (by simp only [u2,Result.toState,SGR,rfcLoopInit.res,RegFile.get,E.eval,BinOp.eval];dc)
  rfl hu2_x12 ((hr_li .x13 (by dc)).trans ((hr0 .x13 (by dc)).trans hx13))
  rfl rfl ((hr_li .x17 (by dc)).trans hu1_x17) hu2_node
 refine ((SafeSimRun.steps_then (hsteps0.trans hli) hwalk).then_steps_var (M:=4) ?_).conseq
  (by simp only [rfcLoopInit.res];om) (fun _ _ _ h _ => h)
 rintro u3 w k1 ⟨c',⟨hu3_pc,hu3_node,hbuf3,hr3,hm3,hcost3⟩,_,rfl⟩ _
 have hrt:=symRun_safe_sound rfcRet (CodeAt.sub codeAt_run_fold_chain 82 3 (by dc)) u3 hu3_pc trivial
 set u4:=rfcRet.res.toState u3
 have hr_rt:RegsPreserved [.x10,.x11,.x12] u3 u4:=SymState.regsPreserved rfl u3 _
 have hret:=SafeSteps.of_ret codeAt_run_fold_chain 85 rfl u4 rfl
 set t:=u4.setPC (u4.getReg .x1 &&& ~~~1#64)
 have hu4_x1:u4.getReg .x1=s.getReg .x1 :=
  (hr_rt .x1 (by dc)).trans <| (hr3 .x1 (by dc)).trans <| (hr_li .x1 (by dc)).trans (hr0 .x1 (by dc))
 refine ⟨4,4,t,le_rfl,SafeSteps.of_eq (hrt.trans hret) (by dc) (by dc),
  show u4.getReg .x1 &&& ~~~1#64=_ by rw [hu4_x1],
  ⟨by simp only [t,u4,MGR,Result.toState,SGR,rfcRet.res,RegFile.get,E.eval,BinOp.eval,hu3_node.1,BVZ],
   by simp only [t,u4,MGR,Result.toState,SGR,rfcRet.res,RegFile.get,E.eval,BinOp.eval,hu3_node.2.1,BVZ],
   by simp only [t,u4,MGR,Result.toState,SGR,rfcRet.res,RegFile.get,E.eval,BinOp.eval,hu3_node.2.2,BVZ]⟩,
  s54FoldBufs_keep hc hbuf3 (fun _ _ _ => rfl),
  fun r hr => MachineState.getReg_setPC.trans <|
   (hr_rt r (not_mem_sub (by dc) hr)).trans <|
   (hr3 r (not_mem_sub (by dc) hr)).trans <|
   (hr_li r (not_mem_sub (by dc) hr)).trans (hr0 r (not_mem_sub (by dc) hr)),
  fun a ha => (hm3 a ha).trans (hm0 a fun r hr => ha r (by simp [show r=(0x3600,0x38d0) by simpa using hr])),?_⟩
 simp only [Cost,ExecCost.add,Nat.zero_add,Nat.add_zero,show rfcLoopInit.res.cycles=9 from rfl] at hcost3 ⊢
 om
shrincs_block htLfInit:=rawRun {} ((CODE_ht_tree.drop 194).take  2) (HT 194)  6
shrincs_block htLfPre :=rawRun {} ((CODE_ht_tree.drop 196).take  7) (HT 196) 10
shrincs_block htChPre :=rawRun {} ((CODE_ht_tree.drop 203).take  6) (HT 203) 10
shrincs_block htChPost:=rawRun {} ((CODE_ht_tree.drop 210).take  9) (HT 210) 14
shrincs_block htLfHdr :=rawRun {} ((CODE_ht_tree.drop 219).take 10) (HT 219) 14
shrincs_block htLfCp  :=rawRun {} ((CODE_ht_tree.drop 229).take  5) (HT 229)  8
shrincs_block htLfNxt :=rawRun {} ((CODE_ht_tree.drop 234).take  3) (HT 234)  6
private theorem s54_ht_copy6 (src0 dst0:Nat) (hsrc8:src0 % 8=0) (hdst8:dst0 % 8=0)
    (hsrc_hi:src0+64 ≤ 0x4000) (hdst_lo:0x70000 ≤ dst0) (hdst_hi:dst0+64 ≤ 0x7ce00) :
    ∀ (k:Nat) (s:MachineState),k < 6 ->
     s.pc=HT 229 ->
     s.getReg .x10=W64 (src0+8*k) ->
     s.getReg .x11=W64 (dst0+8*k) ->
     s.getReg .x12=W64 (dst0+48) ->
     ∃ t,SafeSteps s54KgImage s (5*(6 - k)) (5*(6 - k)) t /\
      t.pc=HT 234 /\
      (∀ j,k ≤ j -> j < 6 -> t.getMem (W64 (dst0+16+8*j))=s.getMem (W64 (src0+16+8*j))) /\
      RegsPreserved [.x5,.x10,.x11] s t /\
      MemEqOutside [(dst0+16+8*k,dst0+64)] s t:=by
 have hmb:=mem_bytes_val_ht;have hvl:=vm_lo_val_ht
 intro k
 suffices h:∀ (m k:Nat) (s:MachineState),k+m=6 -> m > 0 ->
     s.pc=HT 229 ->
     s.getReg .x10=W64 (src0+8*k) ->
     s.getReg .x11=W64 (dst0+8*k) ->
     s.getReg .x12=W64 (dst0+48) ->
     ∃ t,SafeSteps s54KgImage s (5*m) (5*m) t /\
      t.pc=HT 234 /\
      (∀ j,k ≤ j -> j < 6 -> t.getMem (W64 (dst0+16+8*j))=s.getMem (W64 (src0+16+8*j))) /\
      RegsPreserved [.x5,.x10,.x11] s t /\
      MemEqOutside [(dst0+16+8*k,dst0+64)] s t by
  intro s hk hpc hx10 hx11 hx12
  exact h (6 - k) k s (by om) (by om) hpc hx10 hx11 hx12
 intro m
 induction m with
 | zero => intro _ _ _ h;om
 | succ m' ih =>
  intro k s hkm _ hpc hx10 hx11 hx12
  have ha10:W64 (src0+8*k)+16#64=W64 (src0+16+8*k):=by
   rw [bv_ofNat_add];exact congrArg (W64) (by om)
  have ha11:W64 (dst0+8*k)+16#64=W64 (dst0+16+8*k):=by
   rw [bv_ofNat_add];exact congrArg (W64) (by om)
  have hstep:=symRun_safe_sound htLfCp (CodeAt.sub codeAt_ht_tree 229 5 (by dc)) s hpc (by
   simp only [Result.obligsSafe,htLfCp.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
    hx10,hx11,ha10,ha11]
   exact ⟨safeAccessValid_of_align8 (by om) (by om) (.inl (by om)),
          safeAccessValid_of_align8 (by om) (by om) (.inl (by om))⟩)
  set u:=htLfCp.res.toState s
  have hru:RegsPreserved [.x5,.x10,.x11] s u:=SymState.regsPreserved rfl s _
  have hu_mem:∀ a:Word,u.getMem a =
      if a=W64 (dst0+16+8*k) then s.getMem (W64 (src0+16+8*k))
      else s.getMem a:=fun a => by
   simp only [u,Result.toState,SGM,htLfCp.res,memEval_cons,memEval_nil,
    Addr.eval,E.eval,BinOp.eval,hx10,hx11,ha10,ha11]
  have hu_x10:u.getReg .x10=W64 (src0+8*(k+1)):=by
   simp only [u,Result.toState,SGR,htLfCp.res,RegFile.get,E.eval,BinOp.eval,hx10,bv_add8]
   exact congrArg (W64) (by om)
  have hu_x11:u.getReg .x11=W64 (dst0+8*(k+1)):=by
   simp only [u,Result.toState,SGR,htLfCp.res,RegFile.get,E.eval,BinOp.eval,hx11,bv_add8]
   exact congrArg (W64) (by om)
  have hu_pc:u.pc=if m'=0 then HT 234 else HT 229:=by
   simp only [u,Result.toState,SPC,htLfCp.res,E.eval,CmpOp.eval,BinOp.eval,hx11,hx12,bv_add8]
   have hult:(W64 (dst0+8*k+8)).ult (W64 (dst0+48))=decide (dst0+8*k+8 < dst0+48):=by
    simp only [BitVec.ult,BVN (by om:dst0+8*k+8 < 2 ^ 64),
     BVN (by om:dst0+48 < 2 ^ 64)]
   rw [hult]
   by_cases hm0:m'=0
   · subst hm0;rw [if_pos rfl,decide_eq_false (by om)];dc
   · rw [if_neg hm0,decide_eq_true (by om)];dc
  have hmu:MemEqOutside [(dst0+16+8*k,dst0+64)] s u:=fun a ha => by
   have ha':=ha (dst0+16+8*k,dst0+64) (by simp)
   rw [hu_mem,if_neg (by intro h;rw [h,BVN (by om)] at ha';om)]
  cases m' with
  | zero =>
   rw [if_pos rfl] at hu_pc
   refine ⟨u,SafeSteps.of_eq hstep (by dc) (by dc),hu_pc,fun j hj1 hj2 => by
    obtain rfl:j=k:=by om
    rw [hu_mem,if_pos rfl],hru,hmu⟩
  | succ m'' =>
   rw [if_neg (by om)] at hu_pc
   obtain ⟨t,hst2,ht_pc,ht_cp,hr2,hm2⟩:=ih (k+1) u (by om) (by om) hu_pc hu_x10 hu_x11
    ((hru .x12 (by dc)).trans hx12)
   refine ⟨t,SafeSteps.of_eq (hstep.trans hst2) (by simp only [htLfCp.res];om) (by simp only [htLfCp.res];om),
    ht_pc,fun j hj1 hj2 => ?_,
    hru.trans hr2 (fun _ h => h) (fun _ h => h),fun a ha => ?_⟩
   · by_cases hjk:j=k
     · subst hjk
       rw [hm2 _ (by intro r hr;rcases (by simpa using hr:r=(dst0+16+8*(j+1),dst0+64)) with rfl
                     rw [BVN (by om)];om),hu_mem,if_pos rfl]
     · rw [ht_cp j (by om) hj2,hu_mem,
        if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om))]
   · have ha':=ha (dst0+16+8*k,dst0+64) (by simp)
     rw [hm2 a (by intro r hr;rcases (by simpa using hr:r=(dst0+16+8*(k+1),dst0+64)) with rfl;om),
         hmu a ha]
private theorem s54_hiBits_step (v:S54F.Table) (c:Nat) (hc:c < 22) (w:Nat -> Node) :
    (W64 (hiBitsOf v c) ||| (W64 (nodeHiBit (w 42)) <<< c)) =
     W64 (hiBitsOf (Function.update v c w) (c+1)):=by
 have heq_prefix:∀ k ≤ c,hiBitsOf (Function.update v c w) k=hiBitsOf v k:=by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
   simp only [hiBitsOf,ih (by om),Function.update_of_ne (show k ≠ c by om)]
 have hstep:hiBitsOf (Function.update v c w) (c+1)=hiBitsOf v c ||| (nodeHiBit (w 42) <<< c):=by
  simp only [hiBitsOf,heq_prefix c le_rfl,Function.update_self]
 rw [hstep]
 apply BVE
 have h1:hiBitsOf v c < 2 ^ 64:=(hiBitsOf_lt v c).trans (Nat.pow_lt_pow_right (by dc) (by om))
 have h2:nodeHiBit (w 42) <<< c < 2 ^ 64:=by
  rw [Nat.shiftLeft_eq]
  have hb:=nodeHiBit_lt2 (w 42)
  have hp:2 ^ c ≤ 2 ^ 22:=Nat.pow_le_pow_right (by dc) (by om)
  have hmul:nodeHiBit (w 42)*2 ^ c ≤ 1*2 ^ 22:=Nat.mul_le_mul (by om) hp
  om
 have h3:hiBitsOf v c ||| (nodeHiBit (w 42) <<< c) < 2 ^ 64:=Nat.or_lt_two_pow h1 h2
 have hnb:nodeHiBit (w 42) < 2 ^ 64:=lt_of_lt_of_le (nodeHiBit_lt2 _) (by dc)
 simp only [BitVec.toNat_or,BitVec.toNat_shiftLeft,BVO,
  NML h1,NML h3,NML hnb,NML h2]
private theorem s54_pairAt_update {c:Nat} {v:S54F.Table} {w:Nat -> Node} {i:Nat} {s:MachineState}
    (hc:c < 22) (hi:i < stagedPairs c) (hp:Survive.Fold91.PairAt (row91 3) 0 c v i s) :
    Survive.Fold91.PairAt (row91 3) 0 (c+1) (Function.update v c w) i s:=by
 have hbd:(row91 3).left i < c /\ (¬ (row91 3).pad i -> (row91 3).left i+1 < c):=by
  have hcheck:∀ c' < 22,∀ i' < stagedPairs c',
      (row91 3).left i' < c' /\ (¬ (row91 3).pad i' -> (row91 3).left i'+1 < c'):=by decide +kernel
  exact hcheck c hc i hi
 have hpeq:(row91 3).pair (Function.update v c w) i=(row91 3).pair v i:=by
  unfold S54F.Row.pair S54F.Row.endAt
  rw [Function.update_of_ne (by om)]
  split
  · rfl
  next hnp => rw [Function.update_of_ne (by have:=hbd.2 hnp;om)]
 refine ⟨hp.treeWord,fun _ => by rw [hpeq];exact hp.fst hbd.1,
  fun h => by rw [hpeq];exact hp.snd (or_iff_not_imp_left.mpr hbd.2),
  fun _ => by
   rw [hpeq]
   have h0:=hp.bits hbd.1
   by_cases hpad:(row91 3).pad i
   · simp only [S54F.Row.pair,hpad,↓reduceIte] at h0 ⊢
     by_cases h1:(row91 3).left i+1 < c
     · rw [if_pos h1] at h0;rw [if_pos (by om)];exact h0
     · rw [if_neg h1] at h0
       by_cases h2:(row91 3).left i+1 < c+1
       · rw [if_pos h2];exact h0
       · rw [if_neg h2];exact h0
   · have h1:=hbd.2 hpad
     rw [if_pos h1] at h0;rw [if_pos (by om)];exact h0⟩
private theorem s54_ht_leaf_chains_safe (co:List Nat) (lf:Nat) (hlf:lf < 412) :
    ∀ (c:Nat) (s:MachineState),c ≤ 22 ->
     s.pc=HT 203 ->
     s.getReg .x3=0x1000#64 ->
     s.getReg .x21=(W64 3 <<< 12) ||| (W64 lf <<< 16) ->
     s.getReg .x24=0#64 ->
     s.getReg .x25=W64 (0x10000+528*lf) ->
     s.getReg .x27=0#64 ->
     DataAt (paddedFoldTable (row91 3)) 0x3900 s ->
     s.getMem 0xff8#64=0#64 ->
     s.getMem 0x1008#64=0#64 ->
     (∀ i < 4,s.getMem (W64 (0x1020+8*i))=0#64) ->
     (∀ i < 10,s.getMem (W64 (pairA i+16))=0#64) ->
     lowAt s (0x1610+16*13) 0 ->
     (∀ j < 22,NodeAt s (W64 (0x10000+528*lf+24*j)) (startOf 3 co lf j)) ->
     SafeSimRun s54KgImage s ((row91 3).runM (address 0 lf) (row91 3).top (startOf 3 co lf) c) (1168*c)
      (fun t v k =>
       t.pc=(if c=22 then HT 219 else HT 203) /\
       t.getReg .x24=W64 (hiBitsOf v c) /\
       t.getReg .x25=W64 (0x10000+528*lf+24*c) /\
       t.getReg .x27=W64 c /\
       DataAt (paddedFoldTable (row91 3)) 0x3900 t /\
       t.getMem 0xff8#64=0#64 /\
       t.getMem 0x1008#64=0#64 /\
       (∀ i < 4,t.getMem (W64 (0x1020+8*i))=0#64) /\
       (∀ i < 10,t.getMem (W64 (pairA i+16))=0#64) /\
       (∀ i < stagedPairs (c - 1),Survive.Fold91.PairAt (row91 3) 0 c v i t) /\
       (∀ j < c,lowAt t (0x1610+16*j) (v j 42)) /\
       (c ≤ 13 -> lowAt t (0x1610+16*13) 0) /\
       RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x16,.x17,.x24,.x25,.x27,.x28,.x29,.x30,.x31] s t /\
       MemEqOutside [(0x1000,0x1060),(0x1610,0x1770),(0x3600,0x38d0)] s t /\
       Cost k (1346*c) (42*c)):=by
 have hmb:=mem_bytes_val_ht;have hvl:=vm_lo_val_ht
 intro c
 induction c with
 | zero =>
  intro s _ hpc hx3 hx21 hx24 hx25 hx27 hro hz0 htw hzs htr hpad13 _
  rw [S54F.Row.runM]
  refine (SafeSimRun.of_steps_val (fun _ _ => 0) (SafeSteps.refl s)).conseq (by dc) ?_
  rintro t v k ⟨rfl,rfl,rfl⟩ _
  refine ⟨by simpa using hpc,hx24,by simpa using hx25,hx27,hro,hz0,htw,hzs,htr,
   fun i hi => by simp [stagedPairs] at hi,fun j hj => by om,fun _ => hpad13,
   RegsPreserved.refl _ _,fun _ _ => rfl,by simp [Cost]⟩
 | succ c ih =>
  intro s hc hpc hx3 hx21 hx24 hx25 hx27 hro hz0 htw hzs htr hpad13 hstarts
  rw [S54F.Row.runM]
  have hprev:=ih s (by om) hpc hx3 hx21 hx24 hx25 hx27 hro hz0 htw hzs htr hpad13 hstarts
  refine (SafeSimRun.bind_flat (m₂:=1168) hprev fun u0 v k1
      ⟨hu0_pc,hu0_x24,hu0_x25,hu0_x27,hro0,hz0_0,htw0,hzs0,htr0,hst0,hsl0,hpad0,hr0,hm0,hcost0⟩ _ => ?_).conseq
   (by om) (fun _ _ _ h _ => h)
  rw [if_neg (by om)] at hu0_pc
  have hu0_x3:u0.getReg .x3=0x1000#64:=(hr0 .x3 (by dc)).trans hx3
  have hu0_x21:u0.getReg .x21=(W64 3 <<< 12) ||| (W64 lf <<< 16) :=
   (hr0 .x21 (by dc)).trans hx21
  have ha25_8:W64 (0x10000+528*lf+24*c)+8#64=W64 (0x10000+528*lf+24*c+8):=bv_add8 _
  have ha25_16:W64 (0x10000+528*lf+24*c)+16#64=W64 (0x10000+528*lf+24*c+16):=bv_add16 _
  have hpre:=symRun_safe_sound htChPre (CodeAt.sub codeAt_ht_tree 203 6 (by dc)) u0 hu0_pc (by
   simp only [Result.obligsSafe,htChPre.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
    hu0_x25,ha25_8,ha25_16,BVZ]
   exact ⟨safeAccessValid_of_align8 (by om) (by om) (.inl (by om)),
          safeAccessValid_of_align8 (by om) (by om) (.inl (by om)),
          safeAccessValid_of_align8 (by om) (by om) (.inl (by om))⟩)
  set u1:=htChPre.res.toState u0
  have hr1:RegsPreserved [.x10,.x11,.x12,.x13,.x25] u0 u1:=SymState.regsPreserved rfl u0 _
  have hcode209:CodeAt s54KgImage (HT 209) [0x74000ef#32]:=CodeAt.sub codeAt_ht_tree 209 1 (by dc)
  obtain ⟨u2,hcall,hu2_pc,hu2_x1,hu2_x1a,hr2,hm2⟩ :=
   s54_call_safe hcode209 rfl (by decide:HT 209+signExtend21 116#21=RFC 0) u1 rfl
  have hst_c:NodeAt u0 (W64 (0x10000+528*lf+24*c)) (startOf 3 co lf c):=by
   have h0:=hstarts c (by om)
   have hk:∀ off ∈ ([0,8,16]:List Nat),
       u0.getMem (W64 (0x10000+528*lf+24*c+off)) =
       s.getMem (W64 (0x10000+528*lf+24*c+off)):=fun off hoff => by
    have:off=0 \/ off=8 \/ off=16:=by simpa using hoff
    exact hm0 _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x1610,0x1770) \/ r=(0x3600,0x38d0)) with rfl | rfl | rfl <;>
                    (rw [BVN (by om)];om))
   rw [NodeAt,bv_add8,bv_add16] at h0 ⊢
   exact ⟨(hk 0 (by simp)).trans h0.1,(hk 8 (by simp)).trans h0.2.1,(hk 16 (by simp)).trans h0.2.2⟩
  have hu2_node:NodeRegs u2 .x10 .x11 .x12 (startOf 3 co lf c):=by
   refine ⟨(hr2 .x10 (by dc)).trans ?_,(hr2 .x11 (by dc)).trans ?_,(hr2 .x12 (by dc)).trans ?_⟩ <;>
    simp only [u1,Result.toState,SGR,htChPre.res,RegFile.get,E.eval,BinOp.eval,Addr.eval,
     hu0_x25,ha25_8,ha25_16,BVZ]
   · exact hst_c.1
   · rw [← ha25_8];exact hst_c.2.1
   · rw [← ha25_16];exact hst_c.2.2
  have hu2_x13:u2.getReg .x13=packHdr0 0 KIND_F_HT 3 lf c 0 0:=by
   rw [hr2 .x13 (by dc)]
   simp only [u1,Result.toState,SGR,htChPre.res,RegFile.get,E.eval,BinOp.eval,
    hu0_x27,hu0_x21,show (28#64:Word).toNat % 64=28 from rfl]
   rw [BitVec.or_comm,← packHdr0_fHt 3 lf c (by dc) (by om) (by om)]
  have htop_c:(row91 3).top c=42:=rfl
  have hwidth_c:(row91 3).width c=43:=rfl
  have hfold:=s54_run_fold_chain_safe lf c hlf (by om) v (startOf 3 co lf c) u2 hu2_pc
   ((hr2 .x3 (by dc)).trans ((hr1 .x3 (by dc)).trans hu0_x3))
   hu2_node hu2_x13
   ((hr2 .x24 (by dc)).trans ((hr1 .x24 (by dc)).trans hu0_x24))
   (fun i hi => (hm2 _).trans (hro0 i hi)) ((hm2 _).trans hz0_0) ((hm2 _).trans htw0)
   (fun i hi => (hm2 _).trans (hzs0 i hi)) (fun i hi => (hm2 _).trans (htr0 i hi))
   (fun i hi => by
    have hp:=hst0 i hi
    exact ⟨(hm2 _).trans hp.treeWord,
     fun h => ⟨(hm2 _).trans (hp.fst h).1,(hm2 _).trans (hp.fst h).2⟩,
     fun h => ⟨(hm2 _).trans (hp.snd h).1,(hm2 _).trans (hp.snd h).2⟩,
     fun h => (hm2 _).trans (hp.bits h)⟩)
   (fun k hk => ⟨(hm2 _).trans (hsl0 k hk).1,(hm2 _).trans (hsl0 k hk).2⟩)
   (fun h13 => ⟨(hm2 _).trans (hpad0 (by om)).1,(hm2 _).trans (hpad0 (by om)).2⟩)
  rw [show (row91 3).top c=42 from rfl,show (row91 3).start (row91 3).top c=0 from rfl]
  have hbody_raw:SafeSimRun s54KgImage u0
      ((row91 3).walkM (address 0 lf) v c 42 0 (startOf 3 co lf c))
      (htChPre.res.steps+1+1152+9)
      (fun u4 w k2 =>
       u4.pc=(if c+1=22 then HT 219 else HT 203) /\
       u4.getReg .x24=W64 (hiBitsOf (Function.update v c w) (c+1)) /\
       u4.getReg .x25=W64 (0x10000+528*lf+24*(c+1)) /\
       u4.getReg .x27=W64 (c+1) /\
       DataAt (paddedFoldTable (row91 3)) 0x3900 u4 /\
       u4.getMem 0xff8#64=0#64 /\
       u4.getMem 0x1008#64=0#64 /\
       (∀ i < 4,u4.getMem (W64 (0x1020+8*i))=0#64) /\
       (∀ i < 10,u4.getMem (W64 (pairA i+16))=0#64) /\
       (∀ i < stagedPairs (c+1 - 1),Survive.Fold91.PairAt (row91 3) 0 (c+1) (Function.update v c w) i u4) /\
       (∀ j < c+1,lowAt u4 (0x1610+16*j) ((Function.update v c w) j 42)) /\
       (c+1 ≤ 13 -> lowAt u4 (0x1610+16*13) 0) /\
       RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x16,.x17,.x24,.x25,.x27,.x28,.x29,.x30,.x31] u0 u4 /\
       MemEqOutside [(0x1000,0x1060),(0x1610,0x1770),(0x3600,0x38d0)] u0 u4 /\
       Cost k2 1346 42):=by
   refine (SafeSimRun.steps_then (hpre.trans hcall) hfold).then_steps_var (M:=9) ?_
   rintro u3 w k2 ⟨c',⟨hu3_pc,hu3_node,hbuf3,hr3,hm3,hcost3⟩,_,rfl⟩ _
   rw [hu2_x1a] at hu3_pc
   have hu3_pc':u3.pc=HT 210:=hu3_pc.trans (by dc)
   have hu3_x3:u3.getReg .x3=0x1000#64 :=
    (hr3 .x3 (by dc)).trans ((hr2 .x3 (by dc)).trans ((hr1 .x3 (by dc)).trans hu0_x3))
   have hu3_x27:u3.getReg .x27=W64 c :=
    (hr3 .x27 (by dc)).trans ((hr2 .x27 (by dc)).trans ((hr1 .x27 (by dc)).trans hu0_x27))
   have hu3_x24:u3.getReg .x24=W64 (hiBitsOf v c) :=
    (hr3 .x24 (by dc)).trans ((hr2 .x24 (by dc)).trans ((hr1 .x24 (by dc)).trans hu0_x24))
   have hshl4:(W64 c <<< 4:Word)=W64 (16*c):=by
    simpa [Nat.mul_comm] using bv_shl_ofNat_64 (a:=c) (k:=4) (by dc) (by om)
   have ha6_0:(0x1000#64+W64 (16*c))+1552#64=W64 (0x1610+16*c):=by
    rw [bv_ofNat_add,bv_ofNat_add];exact congrArg (W64) (by om)
   have ha6_8:(0x1000#64+W64 (16*c))+1560#64=W64 (0x1610+16*c+8):=by
    rw [bv_ofNat_add,bv_ofNat_add];exact congrArg (W64) (by om)
   have hpost:=symRun_safe_sound htChPost (CodeAt.sub codeAt_ht_tree 210 9 (by dc)) u3 hu3_pc' (by
    simp only [Result.obligsSafe,htChPost.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
     hu3_x3,hu3_x27,show (4#64:Word).toNat % 64=4 from rfl,hshl4,ha6_0,ha6_8]
    exact ⟨safeAccessValid_of_align8 (by om) (by om) (.inl (by om)),
           safeAccessValid_of_align8 (by om) (by om) (.inl (by om))⟩)
   set u4:=htChPost.res.toState u3
   have hr4:RegsPreserved [.x5,.x6,.x24,.x27] u3 u4:=SymState.regsPreserved rfl u3 _
   have hu4_mem:∀ a:Word,u4.getMem a =
       if a=W64 (0x1610+16*c+8) then nodeLo1 (w 42)
       else if a=W64 (0x1610+16*c) then nodeLo0 (w 42)
       else u3.getMem a:=fun a => by
    simp only [u4,Result.toState,SGM,htChPost.res,memEval_cons,memEval_nil,
     Addr.eval,E.eval,BinOp.eval,hu3_x3,hu3_x27,show (4#64:Word).toNat % 64=4 from rfl,
     hshl4,ha6_0,ha6_8,hu3_node.1,hu3_node.2.1]
   have hkeep_not_slot:∀ a:Nat,(a < 0x1610 \/ 0x1770 ≤ a) -> a < MEMORY_BYTES ->
       u4.getMem (W64 a)=u3.getMem (W64 a):=fun a ha hlt => by
    rw [hu4_mem,
     if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
     if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om))]
   have hu4_pc:u4.pc=if c+1=22 then HT 219 else HT 203:=by
    simp only [u4,Result.toState,SPC,htChPost.res,E.eval,CmpOp.eval,BinOp.eval,
     hu3_x27,bv_add1]
    by_cases hc21:c+1=22
    · rw [if_pos hc21,hc21];dc
    · rw [if_neg hc21]
      have hlt:BitVec.ult (W64 (c+1)) 22#64=true:=by
       simp only [BitVec.ult,BVN (by om:c+1 < 2 ^ 64),
        show (22#64:Word).toNat=22 from rfl]
       exact decide_eq_true (by om)
      rw [hlt];dc
   have hu4_x24:u4.getReg .x24=W64 (hiBitsOf (Function.update v c w) (c+1)):=by
    simp only [u4,Result.toState,SGR,htChPost.res,RegFile.get,E.eval,BinOp.eval,
     hu3_x24,hu3_node.2.2,hu3_x27,BVN (by om:c < 2 ^ 64),
     NML (by om:c < 64)]
    exact s54_hiBits_step v c (by om) w
   have hu4_x25:u4.getReg .x25=W64 (0x10000+528*lf+24*(c+1)):=by
    rw [hr4 .x25 (by dc),hr3 .x25 (by dc),hr2 .x25 (by dc)]
    simp only [u1,Result.toState,SGR,htChPre.res,RegFile.get,E.eval,BinOp.eval,
     hu0_x25,bv_add24];exact congrArg (W64) (by om)
   have hu4_x27:u4.getReg .x27=W64 (c+1):=by
    simp only [u4,Result.toState,SGR,htChPost.res,RegFile.get,E.eval,BinOp.eval,
     hu3_x27,bv_add1]
   have hro4:DataAt (paddedFoldTable (row91 3)) 0x3900 u4 :=
    dataAt_row91_3_keep hbuf3.ro fun i hi => hkeep_not_slot (0x3900+8*i) (by om) (by om)
   refine ⟨9,9,u4,le_rfl,SafeSteps.of_eq hpost (by dc) (by dc),
    hu4_pc,hu4_x24,hu4_x25,hu4_x27,hro4,
    (hkeep_not_slot 0xff8 (by om) (by om)).trans hbuf3.z0ff8,
    (hkeep_not_slot 0x1008 (by om) (by om)).trans hbuf3.treeWord,
    fun i hi => (hkeep_not_slot (0x1020+8*i) (by om) (by om)).trans (hbuf3.zeros i hi),
    fun i hi => (hkeep_not_slot (pairA i+16) (by unfold pairA;om) (by unfold pairA;om)).trans (hbuf3.trees i hi),
    fun i hi => by
     rw [Nat.add_sub_cancel] at hi
     have hp3:=s54_pairAt_update (w:=w) (by om) hi (hbuf3.staged i hi)
     have hi10:i < 10:=by unfold stagedPairs at hi;split_ifs at hi <;> om
     have hk:∀ off < 72,u4.getMem (W64 (pairA i+off))=u3.getMem (W64 (pairA i+off)) :=
      fun off hoff => hkeep_not_slot (pairA i+off) (by unfold pairA;om) (by unfold pairA;om)
     exact ⟨(hk 16 (by dc)).trans hp3.treeWord,
      fun h => ⟨(hk 40 (by dc)).trans (hp3.fst h).1,(hk 48 (by dc)).trans (hp3.fst h).2⟩,
      fun h => ⟨(hk 56 (by dc)).trans (hp3.snd h).1,(hk 64 (by dc)).trans (hp3.snd h).2⟩,
      fun h => (hk 0 (by dc)).trans (hp3.bits h)⟩,
    fun j hj => by
     by_cases hjc:j=c
     · subst hjc
       rw [Function.update_self]
       exact ⟨by rw [hu4_mem,if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),if_pos rfl],
              by rw [hu4_mem,if_pos rfl]⟩
     · rw [Function.update_of_ne hjc]
       have hkeep_j:∀ off ∈ ([0,8]:List Nat),
           u4.getMem (W64 (0x1610+16*j+off))=u0.getMem (W64 (0x1610+16*j+off)):=by
        intro off hoff;have:off=0 \/ off=8:=by simpa using hoff
        rw [hu4_mem,
         if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
         if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
         hm3 _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x3600,0x38d0)) with rfl | rfl <;>
                   (rw [BVN (by om)];om)),hm2]
        rfl
       exact ⟨(hkeep_j 0 (by simp)).trans (hsl0 j (by om)).1,
              (hkeep_j 8 (by simp)).trans (hsl0 j (by om)).2⟩,
    fun hc13 => by
     have hkeep_13:∀ off ∈ ([0,8]:List Nat),
         u4.getMem (W64 (0x1610+16*13+off))=u0.getMem (W64 (0x1610+16*13+off)):=by
      intro off hoff;have:off=0 \/ off=8:=by simpa using hoff
      rw [hu4_mem,
       if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
       if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
       hm3 _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x3600,0x38d0)) with rfl | rfl <;>
                 (rw [BVN (by om)];om)),hm2]
      rfl
     exact ⟨(hkeep_13 0 (by simp)).trans (hpad0 (by om)).1,
            (hkeep_13 8 (by simp)).trans (hpad0 (by om)).2⟩,
    fun r hr => (hr4 r (not_mem_sub (by dc) hr)).trans <|
     (hr3 r (not_mem_sub (by dc) hr)).trans <|
     (hr2 r (not_mem_sub (by dc) hr)).trans (hr1 r (not_mem_sub (by dc) hr)),
    fun a ha => by
     have ha1:a.toNat < 0x1000 \/ 0x1060 ≤ a.toNat:=ha (0x1000,0x1060) (by simp)
     have ha2:a.toNat < 0x1610 \/ 0x1770 ≤ a.toNat:=ha (0x1610,0x1770) (by simp)
     have ha3:a.toNat < 0x3600 \/ 0x38d0 ≤ a.toNat:=ha (0x3600,0x38d0) (by simp)
     rw [hu4_mem,
      if_neg (by intro h;rw [h,BVN (by om)] at ha2;om),
      if_neg (by intro h;rw [h,BVN (by om)] at ha2;om),
      hm3 a (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x3600,0x38d0)) with rfl | rfl;exact ha1;exact ha3),
      hm2 a]
     rfl,?_⟩
   simp only [Cost,ExecCost.add,Nat.zero_add,Nat.add_zero,
    show htChPre.res.cycles=6 from rfl,show htChPre.res.steps=6 from rfl] at hcost3 ⊢
   om
  have hbody:=hbody_raw.map (fun w => Function.update v c w)
  rw [map_eq_bind_pure_comp] at hbody
  refine hbody.conseq (by exact le_rfl) ?_
  rintro u4 _ k2 ⟨w,⟨hpc4,hx24_4,hx25_4,hx27_4,hro4,hz0_4,htw4,hzs4,htr4,hst4,hsl4,hpad4,hr4,hm4,hcost4⟩,rfl⟩ _
  refine ⟨hpc4,hx24_4,hx25_4,hx27_4,hro4,hz0_4,htw4,hzs4,htr4,hst4,hsl4,hpad4,
   hr0.trans hr4 (fun _ h => h) (fun _ h => h),
   fun a ha => (hm4 a ha).trans (hm0 a ha),
   ht_cost_mono (ht_cost_add hcost0 hcost4) (by om) (by om)⟩
private theorem packHdr0_wotsLeaf_add (lf hiMask:Nat) (hlf:lf < 412) (hhi:hiMask < 8) :
    (((W64 3 <<< 12) ||| (W64 lf <<< 16))+256#64) ||| (W64 hiMask <<< 40) =
     packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 hiMask:=by
 have hbase:((W64 3 <<< 12) ||| (W64 lf <<< 16):Word)+256#64 =
     packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 0:=by
  apply BVE
  unfold packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF
  simp only [BitVec.ofNat_eq_ofNat,BitVec.zero_or,BitVec.or_zero,
   show (0#64:Word) <<< 28=0#64 from rfl,show (0#64:Word) <<< 33=0#64 from rfl,
   show (0#64:Word) <<< 40=0#64 from rfl,
   show (1#64:Word) <<< 8=256#64 from rfl,
   show (3#64:Word) <<< 12=12288#64 from rfl]
  have hlf16:(W64 lf <<< 16:Word)=W64 (lf*2 ^ 16) :=
   bv_shl_ofNat_64 (by dc) (by om)
  rw [hlf16]
  have or_shift16 (a b:Nat) (ha:a < 2 ^ 16):a ||| (b*2 ^ 16)=a+b*2 ^ 16:=by
   apply Nat.eq_of_testBit_eq;intro i
   have h2:(b*2 ^ 16+a).testBit i=if i < 16 then a.testBit i else b.testBit (i - 16):=by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with hi
    · have hd:2 ^ 16=2 ^ i*2 ^ (16 - i):=by rw [← Nat.pow_add,Nat.add_sub_cancel' (by om)]
      rw [hd,show b*(2 ^ i*2 ^ (16 - i))=2 ^ i*(b*2 ^ (16 - i)) by ring,
          Nat.mul_add_div (Nat.two_pow_pos i),
          show b*2 ^ (16 - i)=2*(b*2 ^ (16 - i - 1)) by
           rw [← Nat.mul_left_comm,← Nat.pow_succ'];congr 2;om,
          Nat.mul_add_mod]
    · have hd:2 ^ i=2 ^ 16*2 ^ (i - 16):=by rw [← Nat.pow_add,Nat.add_sub_cancel' (by om)]
      rw [hd,← Nat.div_div_eq_div_mul,Nat.mul_comm b,Nat.mul_add_div (by decide:0 < 2 ^ 16),
          Nat.div_eq_of_lt ha,Nat.add_zero]
   rw [Nat.testBit_or,Nat.add_comm,h2,← Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
   split_ifs with hi
   · simp [show ¬(16 ≤ i) by om]
   · have:a.testBit i=false:=Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by dc) (by om)))
     simp [this,show 16 ≤ i by om]
  have hd1:(12288:Nat) ||| (lf*2 ^ 16)=12288+lf*2 ^ 16:=or_shift16 12288 lf (by dc)
  have hd2:(256:Nat) ||| 12288=256+12288:=by dc
  have hd3:(256+12288) ||| (lf*2 ^ 16)=256+12288+lf*2 ^ 16:=or_shift16 (256+12288) lf (by dc)
  simp only [BVA,BitVec.toNat_or,BVO,
   NML (by om:lf*2 ^ 16 < 2 ^ 64),
   show (12288 % 2 ^ 64:Nat)=12288 from rfl,
   show (256 % 2 ^ 64:Nat)=256 from rfl,hd1,hd2,hd3]
  om
 rw [hbase]
 exact packHdr0_or_hiMask KIND_WOTS_LEAF 3 lf 0 0 hiMask (by om)
private theorem s54_ht_leaves_safe (co:List Nat) (s:MachineState)
    (hpc:s.pc=HT 194)
    (hx2:s.getReg .x2=0xfffd30#64)
    (hx3:s.getReg .x3=0x1000#64)
    (hro:DataAt (paddedFoldTable (row91 3)) 0x3900 s)
    (hz0:s.getMem 0xff8#64=0#64)
    (htw:s.getMem 0x1008#64=0#64)
    (hzs:∀ i < 4,s.getMem (W64 (0x1020+8*i))=0#64)
    (htr:∀ i < 10,s.getMem (W64 (pairA i+16))=0#64)
    (hztip:∀ lf < 412,s.getMem (W64 (0x70000+128*lf+8))=0#64)
    (hstarts:∀ lf < 412,∀ c < 22,NodeAt s (W64 (0x10000+528*lf+24*c)) (startOf 3 co lf c)) :
    SafeSimRun s54KgImage s (seqM (fun lf => htLeafM 3 0 lf co false) 412 0) (412*25750+3)
     (fun t ls k =>
      t.pc=S54_PC_ms_search /\
      t.getReg .x2=0xfffd30#64 /\
      t.getReg .x3=0x1000#64 /\
      t.getMem 0x1008#64=0#64 /\
      t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
      TipStaged128 t (ls.map Prod.fst) /\
      MemEqOutside [(0x1000,0x1060),(0x1610,0x1770),(0x3600,0x38d0),(0x70000,0x7ce00)] s t /\
      Cost k (412*29670+3) (412*924)):=by
 have hmb:=mem_bytes_val_ht;have hvl:=vm_lo_val_ht
 have hinit:=symRun_safe_sound htLfInit (CodeAt.sub codeAt_ht_tree 194 2 (by dc)) s hpc trivial
 set u0:=htLfInit.res.toState s
 have hru0:RegsPreserved [.x23,.x25] s u0:=SymState.regsPreserved rfl s _
 let I:Nat -> List (List Node × Active) -> MachineState -> Prop:=fun lf acc t =>
  t.pc=(if lf=412 then HT 237 else HT 196) /\
  acc.length=lf /\
  t.getReg .x2=0xfffd30#64 /\
  t.getReg .x3=0x1000#64 /\
  t.getReg .x23=W64 lf /\
  t.getReg .x25=W64 (0x10000+528*lf) /\
  DataAt (paddedFoldTable (row91 3)) 0x3900 t /\
  t.getMem 0xff8#64=0#64 /\
  t.getMem 0x1008#64=0#64 /\
  (∀ i < 4,t.getMem (W64 (0x1020+8*i))=0#64) /\
  (∀ i < 10,t.getMem (W64 (pairA i+16))=0#64) /\
  (∀ j < 412,t.getMem (W64 (0x70000+128*j+8))=0#64) /\
  (∀ j < lf,
   let xs:=(acc.map Prod.fst).getD j []
   xs.length=3 /\
   t.getMem (W64 (0x70000+128*j+8))=0#64 /\
   (∀ k < 3,
    t.getMem (W64 (0x70000+128*j+16+16*k))=nodeLo0 (xs.getD k 0) /\
    t.getMem (W64 (0x70000+128*j+24+16*k))=nodeLo1 (xs.getD k 0)) /\
   t.getMem (W64 (0x70000+128*j+64)) =
    packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 j 0 0 (hiMaskOf xs)) /\
  MemEqOutside [(0x1000,0x1060),(0x1610,0x1770),(0x3600,0x38d0),(0x70000,0x7ce00)] s t
 have hloop:=safeSeqM_run (image:=s54KgImage) (f:=fun lf => htLeafM 3 0 lf co false)
  (I:=I) (n:=412) (m:=25750) (K:=29670) (B:=924) (fun lf acc t hlf hI => by
   obtain ⟨ht_pc,hlen,ht_x2,ht_x3,ht_x23,ht_x25,hro_t,hz0_t,htw_t,hzs_t,htr_t,hztip_t,htips_t,hm_t⟩:=hI
   rw [if_neg (by om)] at ht_pc
   have hpre:=symRun_safe_sound htLfPre (CodeAt.sub codeAt_ht_tree 196 7 (by dc)) t ht_pc (by
    simp only [Result.obligsSafe,htLfPre.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,ht_x3]
    exact ⟨by dc,by decide⟩)
   set t1:=htLfPre.res.toState t
   have hr1:RegsPreserved [.x5,.x21,.x24,.x27] t t1:=SymState.regsPreserved rfl t _
   have ht1_mem:∀ a:Word,t1.getMem a =
       if a=W64 (0x1610+16*13+8) then 0#64
       else if a=W64 (0x1610+16*13) then 0#64
       else t.getMem a:=fun a => by
    simp only [t1,Result.toState,SGM,htLfPre.res,memEval_cons,memEval_nil,
     Addr.eval,E.eval,ht_x3,show (0x1000#64:Word)+1768#64=W64 (0x1610+16*13+8) from rfl,
     show (0x1000#64:Word)+1760#64=W64 (0x1610+16*13) from rfl]
   have ht1_keep:∀ a:Nat,(a < 0x1610 \/ 0x1770 ≤ a) -> a < MEMORY_BYTES ->
       t1.getMem (W64 a)=t.getMem (W64 a):=fun a ha hlt => by
    rw [ht1_mem,
     if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
     if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om))]
   have ht1_x21:t1.getReg .x21=(W64 3 <<< 12) ||| (W64 lf <<< 16):=by
    simp only [t1,Result.toState,SGR,htLfPre.res,RegFile.get,E.eval,BinOp.eval,
     ht_x23,show (16#64:Word).toNat % 64=16 from rfl];rfl
   have hpad13:lowAt t1 (0x1610+16*13) 0 :=
    ⟨by rw [ht1_mem,if_neg (by dc),if_pos rfl];rfl,
     by rw [ht1_mem,if_pos rfl];rfl⟩
   have hstarts1:∀ j < 22,NodeAt t1 (W64 (0x10000+528*lf+24*j)) (startOf 3 co lf j):=fun j hj => by
    have h0:=hstarts lf hlf j hj
    have hk:∀ off ∈ ([0,8,16]:List Nat),
        t1.getMem (W64 (0x10000+528*lf+24*j+off)) =
        s.getMem (W64 (0x10000+528*lf+24*j+off)):=fun off hoff => by
     have:off=0 \/ off=8 \/ off=16:=by simpa using hoff
     rw [ht1_keep _ (by om) (by om)]
     exact hm_t _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x1610,0x1770) \/ r=(0x3600,0x38d0) \/ r=(0x70000,0x7ce00)) with rfl | rfl | rfl | rfl <;>
                      (rw [BVN (by om)];om))
    rw [NodeAt,bv_add8,bv_add16] at h0 ⊢
    exact ⟨(hk 0 (by simp)).trans h0.1,(hk 8 (by simp)).trans h0.2.1,(hk 16 (by simp)).trans h0.2.2⟩
   have hchains:=s54_ht_leaf_chains_safe co lf hlf 22 t1 le_rfl rfl
    ((hr1 .x3 (by dc)).trans ht_x3) ht1_x21 rfl
    ((hr1 .x25 (by dc)).trans ht_x25) rfl
    (dataAt_row91_3_keep hro_t fun i hi => ht1_keep (0x3900+8*i) (by om) (by om))
    ((ht1_keep 0xff8 (by om) (by om)).trans hz0_t)
    ((ht1_keep 0x1008 (by om) (by om)).trans htw_t)
    (fun i hi => (ht1_keep (0x1020+8*i) (by om) (by om)).trans (hzs_t i hi))
    (fun i hi => (ht1_keep (pairA i+16) (by unfold pairA;om) (by unfold pairA;om)).trans (htr_t i hi))
    hpad13 hstarts1
   rw [show htLeafM 3 0 lf co false =
       ((row91 3).runM (address 0 lf) (row91 3).top (startOf 3 co lf) 22 >>= fun v =>
         pure ((row91 3).roots v,([]:Active))) from rfl]
   have hpost_raw:SafeSimRun s54KgImage t
       ((row91 3).runM (address 0 lf) (row91 3).top (startOf 3 co lf) 22)
       (htLfPre.res.steps+(1168*22)+43)
       (fun t5 v k => I (lf+1) (acc ++ [((row91 3).roots v,([]:Active))]) t5 /\ Cost k 29670 924):=by
    refine (SafeSimRun.steps_then hpre hchains).then_steps_var (M:=43) ?_
    rintro t2 v k1 ⟨c',⟨ht2_pc,ht2_x24,ht2_x25,_,hro2,hz0_2,htw2,hzs2,htr2,_,hsl2,_,hr2,hm2,hcost2⟩,_,rfl⟩ _
    rw [if_pos rfl] at ht2_pc
    have ht2_x2:t2.getReg .x2=0xfffd30#64:=(hr2 .x2 (by dc)).trans ((hr1 .x2 (by dc)).trans ht_x2)
    have ht2_x3:t2.getReg .x3=0x1000#64:=(hr2 .x3 (by dc)).trans ((hr1 .x3 (by dc)).trans ht_x3)
    have ht2_x21:t2.getReg .x21=(W64 3 <<< 12) ||| (W64 lf <<< 16) :=
     (hr2 .x21 (by dc)).trans ht1_x21
    have ht2_x23:t2.getReg .x23=W64 lf:=(hr2 .x23 (by dc)).trans ((hr1 .x23 (by dc)).trans ht_x23)
    have hshl7:(W64 lf <<< 7:Word)=W64 (128*lf):=by
     simpa [Nat.mul_comm] using bv_shl_ofNat_64 (a:=lf) (k:=7) (by dc) (by om)
    have htip_base:W64 (128*lf)+0x70000#64=W64 (0x70000+128*lf):=by
     rw [bv_ofNat_add];exact congrArg (W64) (by om)
    have htip_64:W64 (0x70000+128*lf)+64#64=W64 (0x70000+128*lf+64):=bv_ofNat_add _ 64
    have htip_40:W64 (128*lf)+0x70040#64=W64 (0x70000+128*lf+64):=by
     rw [bv_ofNat_add];exact congrArg (W64) (by om)
    have hhdr:=symRun_safe_sound htLfHdr (CodeAt.sub codeAt_ht_tree 219 10 (by dc)) t2 ht2_pc (by
     simp only [Result.obligsSafe,htLfHdr.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
      ht2_x23,show (7#64:Word).toNat % 64=7 from rfl,hshl7,htip_base,htip_64,htip_40]
     exact safeAccessValid_of_align8 (by om) (by om) (.inl (by om)))
    set t3:=htLfHdr.res.toState t2
    have hr3:RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x24] t2 t3:=SymState.regsPreserved rfl t2 _
    have hshr19:W64 (hiBitsOf v 22) >>> 19 =
        W64 (hiMaskOf ((row91 3).roots v)):=by
     rw [← hiBitsOf_top3 v]
     apply BVE
     have hlt22:hiBitsOf v 22 < 2 ^ 64:=(hiBitsOf_lt v 22).trans (by dc)
     have hlt_s:hiBitsOf v 22 >>> 19 < 2 ^ 64:=by
      rw [Nat.shiftRight_eq_div_pow];exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt22
     simp only [BitVec.toNat_ushiftRight,BVO,NML hlt22,NML hlt_s]
    have hhi_lt8:hiMaskOf ((row91 3).roots v) < 8:=by
     have:(row91 3).roots v=[v 19 42,v 20 42,v 21 42]:=rfl
     rw [this];simp only [hiMaskOf,List.zipIdx,List.foldl]
     have:=nodeHiBit_lt2 (v 19 42);have:=nodeHiBit_lt2 (v 20 42);have:=nodeHiBit_lt2 (v 21 42);om
    have ht3_mem:∀ a:Word,t3.getMem a =
        if a=W64 (0x70000+128*lf+64) then
         packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 (hiMaskOf ((row91 3).roots v))
        else t2.getMem a:=fun a => by
     simp only [t3,Result.toState,SGM,htLfHdr.res,memEval_cons,memEval_nil,
      Addr.eval,E.eval,BinOp.eval,ht2_x23,ht2_x21,ht2_x24,
      show (7#64:Word).toNat % 64=7 from rfl,show (19#64:Word).toNat % 64=19 from rfl,
      show (40#64:Word).toNat % 64=40 from rfl,hshl7,htip_base,htip_64,htip_40,hshr19]
     rw [packHdr0_wotsLeaf_add lf _ hlf hhi_lt8]
    have ht3_x10:t3.getReg .x10=W64 0x1730:=by
     simp only [t3,Result.toState,SGR,htLfHdr.res,RegFile.get,E.eval,BinOp.eval,ht2_x3];dc
    have ht3_x11:t3.getReg .x11=W64 (0x70000+128*lf):=by
     simp only [t3,Result.toState,SGR,htLfHdr.res,RegFile.get,E.eval,BinOp.eval,
      ht2_x23,show (7#64:Word).toNat % 64=7 from rfl,hshl7,htip_base]
    have ht3_x12:t3.getReg .x12=W64 (0x70000+128*lf+48):=by
     simp only [t3,Result.toState,SGR,htLfHdr.res,RegFile.get,E.eval,BinOp.eval,
      ht2_x23,show (7#64:Word).toNat % 64=7 from rfl,hshl7,htip_base,bv_ofNat_add]
     exact congrArg (W64) (by om)
    obtain ⟨t4,hcp,ht4_pc,ht4_cp,hr4,hm4⟩ :=
     s54_ht_copy6 0x1730 (0x70000+128*lf) (by dc) (by om) (by dc) (by om) (by om)
      0 t3 (by dc) rfl (by simpa using ht3_x10) (by simpa using ht3_x11) ht3_x12
    have hnxt:=symRun_safe_sound htLfNxt (CodeAt.sub codeAt_ht_tree 234 3 (by dc)) t4 ht4_pc trivial
    set t5:=htLfNxt.res.toState t4
    have hr5:RegsPreserved [.x5,.x23] t4 t5:=SymState.regsPreserved rfl t4 _
    have ht4_x23:t4.getReg .x23=W64 lf:=(hr4 .x23 (by dc)).trans ((hr3 .x23 (by dc)).trans ht2_x23)
    have ht5_pc:t5.pc=if lf+1=412 then HT 237 else HT 196:=by
     simp only [t5,Result.toState,SPC,htLfNxt.res,E.eval,CmpOp.eval,BinOp.eval,
      ht4_x23,bv_add1]
     by_cases h411:lf+1=412
     · rw [if_pos h411,h411];dc
     · rw [if_neg h411]
       have hlt:BitVec.ult (W64 (lf+1)) 412#64=true:=by
        simp only [BitVec.ult,BVN (by om:lf+1 < 2 ^ 64),
         show (412#64:Word).toNat=412 from rfl]
        exact decide_eq_true (by om)
       rw [hlt];dc
    have ht5_keep_lo:∀ a:Nat,a < 0x70000 ->
        t5.getMem (W64 a)=t2.getMem (W64 a):=fun a ha => by
     change t4.getMem (W64 a)=_
     rw [hm4 _ (by intro r hr;rcases (by simpa using hr:r=(0x70000+128*lf+16,0x70000+128*lf+64)) with rfl
                   rw [BVN (by om)];om),
         ht3_mem,if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om))]
    have hmt5:MemEqOutside [(0x1000,0x1060),(0x1610,0x1770),(0x3600,0x38d0),(0x70000,0x7ce00)] s t5:=fun a ha => by
     have ha4:a.toNat < 0x70000 \/ 0x7ce00 ≤ a.toNat:=ha (0x70000,0x7ce00) (by simp)
     have ha2:a.toNat < 0x1610 \/ 0x1770 ≤ a.toNat:=ha (0x1610,0x1770) (by simp)
     change t4.getMem a=_
     rw [hm4 a (by intro r hr;rcases (by simpa using hr:r=(0x70000+128*lf+16,0x70000+128*lf+64)) with rfl;om),
         ht3_mem,if_neg (by intro h;rw [h,BVN (by om)] at ha4;om),
         hm2 a (by intro r hr;exact ha r (by rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x1610,0x1770) \/ r=(0x3600,0x38d0)) with rfl | rfl | rfl <;> simp)),
         ht1_mem,
         if_neg (by intro h;rw [h,BVN (by om)] at ha2;om),
         if_neg (by intro h;rw [h,BVN (by om)] at ha2;om),
         hm_t a ha]
    have htips_next:∀ j < lf+1,
        let xs:=((acc ++ [((row91 3).roots v,([]:Active))]).map Prod.fst).getD j []
        xs.length=3 /\
        t5.getMem (W64 (0x70000+128*j+8))=0#64 /\
        (∀ k < 3,
         t5.getMem (W64 (0x70000+128*j+16+16*k))=nodeLo0 (xs.getD k 0) /\
         t5.getMem (W64 (0x70000+128*j+24+16*k))=nodeLo1 (xs.getD k 0)) /\
        t5.getMem (W64 (0x70000+128*j+64)) =
         packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 j 0 0 (hiMaskOf xs):=fun j hj => by
     dsimp only
     rw [List.map_append,List.map_cons,List.map_nil]
     by_cases hjlf:j < lf
     · have hget:(acc.map Prod.fst ++ [(row91 3).roots v]).getD j []=(acc.map Prod.fst).getD j []:=by
        rw [List.getD_eq_getElem _ _ (by simp [hlen];om),List.getElem_append_left (by simp [hlen];om),
            List.getD_eq_getElem _ _ (by simp [hlen];om)]
       rw [hget]
       have hkeep_j:∀ off < 128,
           t5.getMem (W64 (0x70000+128*j+off))=t.getMem (W64 (0x70000+128*j+off)):=fun off hoff => by
        change t4.getMem _=_
        rw [hm4 _ (by intro r hr;rcases (by simpa using hr:r=(0x70000+128*lf+16,0x70000+128*lf+64)) with rfl
                      rw [BVN (by om)];om),
            ht3_mem,if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
            hm2 _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x1610,0x1770) \/ r=(0x3600,0x38d0)) with rfl | rfl | rfl <;>
                      (rw [BVN (by om)];om)),
            ht1_keep _ (by om) (by om)]
       obtain ⟨hl,h8,hnds,h64⟩:=htips_t j hjlf
       exact ⟨hl,(hkeep_j 8 (by dc)).trans h8,
        fun k hk => ⟨(by rw [Nat.add_assoc];exact (hkeep_j (16+16*k) (by om)).trans (by rw [← Nat.add_assoc];exact (hnds k hk).1)),
                     (by rw [Nat.add_assoc];exact (hkeep_j (24+16*k) (by om)).trans (by rw [← Nat.add_assoc];exact (hnds k hk).2))⟩,
        (hkeep_j 64 (by dc)).trans h64⟩
     · obtain rfl:lf=j:=by om
       have hget:(acc.map Prod.fst ++ [(row91 3).roots v]).getD lf []=(row91 3).roots v:=by
        rw [List.getD_eq_getElem _ _ (by simp [hlen]),List.getElem_append_right (by simp [hlen])]
        simp [hlen]
       rw [hget]
       have hroots:(row91 3).roots v=[v 19 42,v 20 42,v 21 42]:=rfl
       have h8:t5.getMem (W64 (0x70000+128*lf+8))=0#64:=by
        change t4.getMem _=_
        rw [hm4 _ (by intro r hr;rcases (by simpa using hr:r=(0x70000+128*lf+16,0x70000+128*lf+64)) with rfl
                      rw [BVN (by om)];om),
            ht3_mem,if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
            hm2 _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x1610,0x1770) \/ r=(0x3600,0x38d0)) with rfl | rfl | rfl <;>
                      (rw [BVN (by om)];om)),
            ht1_keep _ (by om) (by om)]
        exact hztip_t lf hlf
       refine ⟨by rw [hroots];rfl,h8,fun k hk => ?_,?_⟩
       · have hc0:=ht4_cp (2*k) (by om) (by om)
         have hc1:=ht4_cp (2*k+1) (by om) (by om)
         have hsl:=hsl2 (19+k) (by om)
         have hk_eq:((row91 3).roots v).getD k 0=v (19+k) 42:=by
          rw [hroots];interval_cases k <;> rfl
         rw [hk_eq]
         have heq0:0x70000+128*lf+16+16*k=0x70000+128*lf+16+8*(2*k):=by om
         have heq1:0x70000+128*lf+24+16*k=0x70000+128*lf+16+8*(2*k+1):=by om
         have hs0:0x1730+16+8*(2*k)=0x1610+16*(19+k):=by om
         have hs1:0x1730+16+8*(2*k+1)=0x1610+16*(19+k)+8:=by om
         refine ⟨by change t4.getMem _=_;rw [heq0,hc0,ht3_mem,
                      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),hs0];exact hsl.1,
                 by change t4.getMem _=_;rw [heq1,hc1,ht3_mem,
                      if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),hs1];exact hsl.2⟩
       · change t4.getMem _=_
         rw [hm4 _ (by intro r hr;rcases (by simpa using hr:r=(0x70000+128*lf+16,0x70000+128*lf+64)) with rfl
                       rw [BVN (by om)];om),
             ht3_mem,if_pos rfl]
    refine ⟨43,43,t5,le_rfl,
     SafeSteps.of_eq ((hhdr.trans hcp).trans hnxt)
      (by simp only [htLfHdr.res,htLfNxt.res]) (by simp only [htLfHdr.res,htLfNxt.res]),
     ⟨ht5_pc,by simp [hlen],
      (hr5 .x2 (by dc)).trans ((hr4 .x2 (by dc)).trans ((hr3 .x2 (by dc)).trans ht2_x2)),
      (hr5 .x3 (by dc)).trans ((hr4 .x3 (by dc)).trans ((hr3 .x3 (by dc)).trans ht2_x3)),
      by simp only [t5,Result.toState,SGR,htLfNxt.res,RegFile.get,E.eval,BinOp.eval,ht4_x23,bv_add1],
      by rw [hr5 .x25 (by dc),hr4 .x25 (by dc),hr3 .x25 (by dc),ht2_x25];exact congrArg (W64) (by om),
      dataAt_row91_3_keep hro2 fun i hi => ht5_keep_lo (0x3900+8*i) (by om),
      (ht5_keep_lo 0xff8 (by dc)).trans hz0_2,
      (ht5_keep_lo 0x1008 (by dc)).trans htw2,
      fun i hi => (ht5_keep_lo (0x1020+8*i) (by om)).trans (hzs2 i hi),
      fun i hi => (ht5_keep_lo (pairA i+16) (by unfold pairA;om)).trans (htr2 i hi),
      fun j hj => by
       change t4.getMem _=_
       rw [hm4 _ (by intro r hr;rcases (by simpa using hr:r=(0x70000+128*lf+16,0x70000+128*lf+64)) with rfl
                     rw [BVN (by om)];om),
           ht3_mem,if_neg (Survive.Fold91.ofNat_ne (by om) (by om) (by om)),
           hm2 _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x1610,0x1770) \/ r=(0x3600,0x38d0)) with rfl | rfl | rfl <;>
                     (rw [BVN (by om)];om)),
           ht1_keep _ (by om) (by om)]
       exact hztip_t j hj,
      htips_next,hmt5⟩,?_⟩
    simp only [Cost,ExecCost.add,Nat.zero_add,Nat.add_zero,
     show htLfPre.res.cycles=7 from rfl,show htLfPre.res.steps=7 from rfl] at hcost2 ⊢
    om
   have hpost_all:=hpost_raw.map (fun v => ((row91 3).roots v,([]:Active)))
   rw [map_eq_bind_pure_comp] at hpost_all
   refine hpost_all.conseq (by dc) ?_
   rintro u _ k ⟨v,hres,rfl⟩ _
   exact hres)
  412 0 [] u0 rfl
  ⟨rfl,rfl,(hru0 .x2 (by dc)).trans hx2,(hru0 .x3 (by dc)).trans hx3,rfl,rfl,
   hro,hz0,htw,hzs,htr,hztip,fun j hj => by om,fun _ _ => rfl⟩
 refine ((SafeSimRun.steps_then hinit hloop).then_steps_var (M:=1) ?_).conseq
  le_rfl (fun _ _ _ h _ => h)
 rintro u ls c ⟨c',⟨⟨hu_pc,_,hu_x2,hu_x3,_,_,_,_,htw',hzs',_,_,htips,hmu⟩,hcost'⟩,_,rfl⟩ _
 rw [if_pos rfl] at hu_pc
 have hcode237:CodeAt s54KgImage (HT 237) [0x15c0006f#32]:=CodeAt.sub codeAt_ht_tree 237 1 (by dc)
 obtain ⟨t,hjmp,ht_pc,hrt,hmt⟩ :=
  s54_jmp_safe hcode237 rfl (by decide:HT 237+signExtend21 348#21=S54_PC_ms_search) u hu_pc
 refine ⟨1,1,t,le_rfl,hjmp,ht_pc,(hrt .x2).trans hu_x2,(hrt .x3).trans hu_x3,
  (hmt _).trans htw',(hmt _).trans (hzs' 2 (by dc)),(hmt _).trans (hzs' 3 (by dc)),fun lf hlf => by
   obtain ⟨hl,h8,hnds,h64⟩:=htips lf hlf
   exact ⟨hl,(hmt _).trans h8,fun k hk => ⟨(hmt _).trans (hnds k hk).1,(hmt _).trans (hnds k hk).2⟩,(hmt _).trans h64⟩,
  fun a ha => (hmt a).trans (hmu a ha),?_⟩
 simp only [Cost,ExecCost.add,Nat.zero_add,Nat.add_zero,show htLfInit.res.cycles=2 from rfl] at hcost' ⊢
 om
theorem s54_ht_tree_safe (sk:SecretKey) (s:MachineState)
    (hpc:s.pc=S54_PC_ht_tree)
    (hx2:s.getReg .x2=0xfffd30#64)
    (hx3:s.getReg .x3=0x1000#64)
    (hseed:SkSeedInMem s (skSeedOf sk))
    (htab:S54MsTabAt s 0xfffd30#64)
    (hro:DataAt (paddedFoldTable (row91 3)) 0x3900 s)
    (hroot0:s.getMem 0xfffff0#64=W64 (htRoot 3 % 2 ^ 64))
    (hroot1:s.getMem 0xfffff8#64=W64 (htRoot 3 / 2 ^ 64))
    (hzlo:∀ a:Word,32 ≤ a.toNat -> a.toNat < 0x3900 -> s.getMem a=0#64)
    (hzhi:∀ a:Word,0x3f10 ≤ a.toNat -> a.toNat < 0xfffd30 -> s.getMem a=0#64) :
    SafeSimRun s54KgImage s (htLeavesM (skSeedOf sk) 3 0 none) 1080000000
     (fun u lv k =>
      u.pc=S54_PC_ms_search /\
      u.getReg .x2=0xfffd30#64 /\
      u.getReg .x3=0x1000#64 /\
      S54MsTabAt u 0xfffd30#64 /\
      TipStaged128 u lv.1 /\
      u.getMem 0x1008#64=0#64 /\
      u.getMem 0x1030#64=0#64 /\ u.getMem 0x1038#64=0#64 /\
      (∀ a:Word,0x50000 ≤ a.toNat -> a.toNat < 0x70000 -> u.getMem a=0#64) /\
      (∀ a:Word,0x7ce00 ≤ a.toNat -> a.toNat < 0xfffcb8 -> u.getMem a=0#64) /\
      Cost k 1595000000 380854):=by
 have hmb:=mem_bytes_val_ht
 unfold htLeavesM coefsM
 simp only [htCalls,htCoefs,htN,bind_assoc,pure_bind]
 have h1:=s54_ht_prf_safe s (skSeedOf sk) hpc hx2 hx3 hseed (fun k hk =>
  hzlo (W64 (0x1020+8*k)) (by rw [BVN (by om)];om)
   (by rw [BVN (by om)];om))
 refine (SafeSimRun.bind_flat (m₂:=1079999000) h1 fun u1 as c1
     ⟨hu1_pc,hu1_x2,hu1_x3,hu1_x18,hu1_x9,hlen1,hws1,hm8_1,hz1020_1,hm1,hcost1⟩ _ => ?_).conseq
  (by dc) (fun _ _ _ h _ => h)
 obtain ⟨u2,st2,cy2,hst2,hcy2,hsteps2,hu2_pc,hu2_x2,hu2_x3,hco2,hm2⟩ :=
  s54_ht_coefs_safe u1 (as.flatMap ansWords32) hu1_pc hu1_x2 hu1_x3 hu1_x18 hu1_x9
   (by rw [List.length_flatMap,show (as.map fun x => (ansWords32 x).length)=List.replicate as.length 8 by
         simp [ansWords32_len],List.sum_replicate,smul_eq_mul,hlen1])
   hws1
 have hco_eq:coefsOf 329 (wordValue32 (as.flatMap ansWords32))=coefsOf 329 (joinAns as):=by
  rw [wordValue32_flatMap_ansWords32]
 rw [hco_eq] at hco2
 have hu2_r0:u2.getMem 0xfffff0#64=W64 (htRoot 3 % 2 ^ 64) :=
  (hm2 _ (by intro r hr;rcases (by simpa using hr:r=(0x4000,0x54c0) \/ r=(0x6000,0x8920)) with rfl | rfl <;> dc)).trans <|
  (hm1 _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1020) \/ r=(0x4000,0x54c0)) with rfl | rfl <;> dc)).trans hroot0
 have hu2_r1:u2.getMem 0xfffff8#64=W64 (htRoot 3 / 2 ^ 64) :=
  (hm2 _ (by intro r hr;rcases (by simpa using hr:r=(0x4000,0x54c0) \/ r=(0x6000,0x8920)) with rfl | rfl <;> dc)).trans <|
  (hm1 _ (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1020) \/ r=(0x4000,0x54c0)) with rfl | rfl <;> dc)).trans hroot1
 have hco_len:(coefsOf 329 (joinAns as)).length=329:=by
  have go:∀ k n,(coefsOf k n).length=k:=fun k => by
   induction k with
   | zero => intro _;rfl
   | succ k ih => intro n;simp [coefsOf,ih]
  exact go 329 _
 obtain ⟨u3,st3,cy3,hst3,hcy3,hsteps3,hu3_pc,hu3_x2,hu3_x3,hstarts3,hm3⟩ :=
  s54_ht_ntt_safe u2 (coefsOf 329 (joinAns as)) hco_len hu2_pc hu2_x2 hu2_x3 hu2_r0 hu2_r1 hco2
 have hkeep_u3:∀ a:Word,
     (a.toNat < 0x1000 \/ (0x1020 ≤ a.toNat /\ a.toNat < 0x4000) \/ (0x451c0 ≤ a.toNat /\ a.toNat < 0xfffcb8) \/ 0xfffd30 ≤ a.toNat) ->
     u3.getMem a=s.getMem a:=fun a ha =>
  (hm3 a (by intro r hr;rcases (by simpa using hr:r=(0x6000,0x8920) \/ r=(0x9000,0xd000) \/ r=(0x10000,0x451c0) \/ r=(0xfffcb8,0xfffd30)) with rfl | rfl | rfl | rfl <;> om)).trans <|
  (hm2 a (by intro r hr;rcases (by simpa using hr:r=(0x4000,0x54c0) \/ r=(0x6000,0x8920)) with rfl | rfl <;> om)).trans <|
  hm1 a (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1020) \/ r=(0x4000,0x54c0)) with rfl | rfl <;> om)
 have hleaves:=s54_ht_leaves_safe (coefsOf 329 (joinAns as)) u3 hu3_pc hu3_x2 hu3_x3
  (dataAt_row91_3_keep hro fun i hi => hkeep_u3 _ (by rw [BVN (by om)];om))
  ((hkeep_u3 0xff8#64 (by dc)).trans (hzlo 0xff8#64 (by dc) (by dc)))
  ((hm3 0x1008#64 (by intro r hr;rcases (by simpa using hr:r=(0x6000,0x8920) \/ r=(0x9000,0xd000) \/ r=(0x10000,0x451c0) \/ r=(0xfffcb8,0xfffd30)) with rfl | rfl | rfl | rfl <;> dc)).trans <|
   (hm2 0x1008#64 (by intro r hr;rcases (by simpa using hr:r=(0x4000,0x54c0) \/ r=(0x6000,0x8920)) with rfl | rfl <;> dc)).trans hm8_1)
  (fun i hi => (hkeep_u3 _ (by rw [BVN (by om)];om)).trans
   (hzlo _ (by rw [BVN (by om)];om) (by rw [BVN (by om)];om)))
  (fun i hi => (hkeep_u3 _ (by rw [BVN (by unfold pairA;om)];unfold pairA;om)).trans
   (hzlo _ (by rw [BVN (by unfold pairA;om)];unfold pairA;om)
    (by rw [BVN (by unfold pairA;om)];unfold pairA;om)))
  (fun lf hlf => (hkeep_u3 _ (by rw [BVN (by om)];om)).trans
   (hzhi _ (by rw [BVN (by om)];om) (by rw [BVN (by om)];om)))
  (fun lf hlf ch hch => by
   rw [show 65536+528*lf+24*ch=65536+24*(22*lf+ch) by om]
   exact hstarts3 lf hlf ch hch)
 have hleaves_eq:(seqM (fun lf => htLeafM 3 0 lf (coefsOf 329 (joinAns as)) ((none == some lf):Bool)) 412 0) =
     seqM (fun lf => htLeafM 3 0 lf (coefsOf 329 (joinAns as)) false) 412 0:=rfl
 rw [hleaves_eq]
 have hfinal:=(SafeSimRun.steps_then (hsteps2.trans hsteps3) hleaves).map
  (fun ls => (ls.map Prod.fst,ls.flatMap Prod.snd))
 rw [map_eq_bind_pure_comp] at hfinal
 refine hfinal.conseq (by om) ?_
 rintro u lv c2 ⟨ls,⟨c',⟨hu_pc,hu_x2,hu_x3,htw',h30',h38',htip',hm4,hcost4⟩,_,rfl⟩,rfl⟩ _
 have hkeep_hi:∀ a:Word,((0x50000 ≤ a.toNat /\ a.toNat < 0x70000) \/ (0x7ce00 ≤ a.toNat /\ a.toNat < 0xfffcb8) \/ 0xfffd30 ≤ a.toNat) ->
     u.getMem a=s.getMem a:=fun a ha =>
  (hm4 a (by intro r hr;rcases (by simpa using hr:r=(0x1000,0x1060) \/ r=(0x1610,0x1770) \/ r=(0x3600,0x38d0) \/ r=(0x70000,0x7ce00)) with rfl | rfl | rfl | rfl <;> om)).trans
   (hkeep_u3 a (by om))
 refine ⟨hu_pc,hu_x2,hu_x3,
  fun i hi => (hkeep_hi _ (by
   rw [show (0xfffd30#64:Word)+W64 (8*i)=W64 (0xfffd30+8*i) from bv_ofNat_add _ _,
       BVN (by om)]
   om)).trans (htab i hi),
  htip',htw',h30',h38',
  fun a h1 h2 => (hkeep_hi a (by om)).trans (hzhi a (by om) (by om)),
  fun a h1 h2 => (hkeep_hi a (by om)).trans (hzhi a (by om) (by om)),?_⟩
 simp only [Cost,ExecCost.add,Nat.zero_add,Nat.add_zero,Nat.mul_add] at hcost1 hcost4 ⊢
 om
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
section
set_option Elab.async false
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine (RootInput KeygenTopP.read_pk)
open ShrincsGolfCandidate.S2769.Machine.Pk (carry carry_eq sum_halves mul_halves test_max residue_sum)
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false
private abbrev KFN (k:Nat):Word:=S54_PC_kg_finish+W64 (4*k)
shrincs_block s54FnPre:=rawRun {} (CODE_kg_finish.take 7) (KFN 0) 10
shrincs_block s54FnRep1:=rawRun { noAlias:=true } ((CODE_kg_finish.drop 8).take 22) (KFN 8) 32
shrincs_block s54FnRep2:=rawRun { noAlias:=true } ((CODE_kg_finish.drop 31).take 11) (KFN 31) 16
shrincs_block fStart:=rawRun {} ((CODE_kg_finish.drop 43).take 1) (KFN 43) 2
shrincs_block fBody:=rawRun {} ((CODE_kg_finish.drop 44).take 11) (KFN 44) 14
shrincs_block s54FnFold:=rawRun {} ((CODE_kg_finish.drop 55).take 3) (KFN 55) 5
private def limb (z:BitVec 256) (i:Nat):Word:=z.extractLsb' (64*(i%4)) 64
private def part (n:Nat) (l h:Word):Nat:=
 if n%2=0 then l.toNat+2^64*h.toNat else h.toNat+2^64*l.toNat
private def total (z:BitVec 256):Nat → Nat
 | 0 => 0
 | n+1 => total z n + part (n+1) (limb z (n+1)) 0
private theorem rotateStep (n:Nat) (w l h:Word) :
 ∃ q,part n (carry w l+h) (carry (carry w l) h+(w+l)) + (2^128-1)*q =
  part (n+1) l h+part (n+1) w 0 := by
 have a:=carry_eq w l
 have b:=carry_eq (carry w l) h
 have := w.isLt
 have := l.isLt
 have := h.isLt
 have := (w+l).isLt
 have e:(carry (carry w l) h+(w+l)).toNat=(carry (carry w l) h).toNat+(w+l).toNat:=by
  rw [BVA,NML (by om)]
 unfold part
 by_cases p:n%2=0
 · refine ⟨(carry w l).toNat,?_⟩
   rw [if_pos p,if_neg (by om),if_neg (by om),show (0:Word).toNat=0 from rfl];om
 · refine ⟨(carry (carry w l) h).toNat,?_⟩
   rw [if_neg p,if_pos (by om),if_pos (by om),show (0:Word).toNat=0 from rfl];om
private theorem foldLoop (z:BitVec 256) :
 ∀ n:Nat,0<n → n≤20 → ∀ s:MachineState,s.pc=KFN 44 →
  s.getReg .x7=W64 n → s.getReg .x12=ADDR_HOUT →
  (∀ i:Nat,s.getMem (ADDR_HOUT+W64 (8*(i%4)))=limb z i) →
  ∃ t q,SafeSteps s54KgImage s (11*n) (11*n) t ∧ t.pc=KFN 55 ∧
   (t.getReg .x20).toNat+2^64*(t.getReg .x5).toNat+(2^128-1)*q =
   part n (s.getReg .x20) (s.getReg .x5)+total z n := by
 intro n
 induction n with
 | zero => intros;om
 | succ n ih =>
  intro _ hn s pc ctr addr mem
  have av:∀ j:Fin 20,
    ((W64 (j.val+1) &&& 3#64) <<< 3) + ADDR_HOUT=ADDR_HOUT+W64 (8*((j.val+1)%4)) ∧
    safeAccessValid (ADDR_HOUT+W64 (8*((j.val+1)%4))) 8=true ∧
    W64 (j.val+1)+0xffffffffffffffff#64=W64 j.val ∧
    (if W64 j.val != 0#64 then KFN 44 else KFN 55)=(if j.val=0 then KFN 55 else KFN 44):=by decide +kernel
  obtain ⟨ha,hv,hd,hp⟩:=av ⟨n,by om⟩
  have st:=symRun_safe_sound fBody (CodeAt.sub codeAt_kg_finish 44 11 (by dc)) s pc (by
   simp only [Result.obligsSafe,fBody.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,
    ctr,addr,BVZ,show (3#64:Word).toNat%64=3 from rfl]
   rw [ha];exact hv)
  let u:=fBody.res.toState s
  have cp:u.getReg .x7=W64 n:=by
   simp only [u,Result.toState,SGR,fBody.res,RegFile.get,E.eval,BinOp.eval,ctr];exact hd
  have pp:u.pc=if n=0 then KFN 55 else KFN 44:=by
   simp only [u,Result.toState,SPC,fBody.res,E.eval,BinOp.eval,CmpOp.eval,ctr]
   rw [hd];exact hp
  obtain ⟨q,hq⟩:∃ q,part n (u.getReg .x20) (u.getReg .x5)+(2^128-1)*q=
   part (n+1) (s.getReg .x20) (s.getReg .x5)+part (n+1) (limb z (n+1)) 0:=by
    simp only [u,Result.toState,SGR,fBody.res,RegFile.get,E.eval,Addr.eval,BinOp.eval,
      ctr,addr,BVZ,show (3#64:Word).toNat%64=3 from rfl]
    rw [ha,mem]
    exact rotateStep _ _ _ _
  rw [total]
  by_cases e:n=0
  · subst n
    rw [if_pos rfl] at pp
    simp only [show total z 0=0 from rfl,zero_add]
    exact ⟨u,q,st,pp,hq⟩
  · rw [if_neg e] at pp
    obtain ⟨t,r,run,pt,val⟩:=ih (by om) (by om) u pp cp addr mem
    refine ⟨t,r+q,SafeSteps.of_eq (st.trans run) ?_ ?_,pt,?_⟩
    · change 11+11*n=11*(n+1);om
    · change 11+11*n=11*(n+1);om
    · om
private theorem total_eq (z:BitVec 256) :
 total z 20 = 5*(z.toNat % 2^128+z.toNat / 2^128) := by
 have h : total z 20 = 5*((limb z 0).toNat+2^64*(limb z 1).toNat+
   (limb z 2).toNat+2^64*(limb z 3).toNat) := by
  simp only [total,part,limb,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,
    show (0:Word).toNat=0 from rfl,↓reduceIte,Nat.one_ne_zero]
  om
 rw [h]
 simp only [limb,Nat.reduceMod,Nat.reduceMul,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
 have:=z.isLt
 om
shrincs_block s54FnZero:=rawRun {} ((CODE_kg_finish.drop 58).take 2) (KFN 58) 4
shrincs_block s54FnOut:=rawRun { noAlias:=true } ((CODE_kg_finish.drop 60).take 4) (KFN 60) 8
private theorem s54_fused_pk_math (p:Node × Node) (z:BitVec 256)
    (l' h':Word) (q:Nat)
    (hs:l'.toNat+2^64*h'.toNat+(2^128-1)*q =
     (W64 (pkSumOf p.1 p.2)).toNat+total z 20) :
    let s4:=W64 (pkSumOf p.1 p.2)
    (if (l' &&& h')+1#64=0#64 then (0#64,0#64) else (l',h')) =
     ((pkRootOf p z).extractLsb' 0 64,(pkRootOf p z).extractLsb' 64 64):=by
 intro s4
 change l'.toNat+2^64*h'.toNat+(2^128-1)*q = s4.toNat+total z 20 at hs
 rw [total_eq] at hs
 have hl:=l'.isLt
 have hh:=h'.isLt
 have hz:=z.isLt
 have hsum_lt:pkSumOf p.1 p.2 < 5:=pkSumOf_lt p.1 p.2
 have hs4_nat:s4.toNat=pkSumOf p.1 p.2:=BVN (hsum_lt.trans (by dc))
 have hPK:PK_MOD=68056473384187692692674921486353642291:=by dc
 have hpk_val:(pkRootOf p z).toNat=s4.toNat+5*(z.toNat % 68056473384187692692674921486353642291):=by
  rw [hs4_nat,pkRootOf,pkPack_toNat,NML hsum_lt,NML (pkHashOf_lt z),← hPK];rfl
 have hkey:l'.toNat+2 ^ 64*h'.toNat=(pkRootOf p z).toNat \/
     (l'.toNat+2 ^ 64*h'.toNat=2 ^ 128 - 1 /\ (pkRootOf p z).toNat=0):=by
  have hS:5*z.toNat=5*(z.toNat % 2 ^ 128+z.toNat / 2 ^ 128)+5*(2 ^ 128 - 1)*(z.toNat / 2 ^ 128):=by
   have:=Nat.div_add_mod z.toNat (2 ^ 128);om
  have hQ:5*z.toNat=(2 ^ 128 - 1)*(z.toNat / 68056473384187692692674921486353642291) +
      5*(z.toNat % 68056473384187692692674921486353642291):=by
   have:=Nat.div_add_mod z.toNat 68056473384187692692674921486353642291;om
  have hRle:l'.toNat+2 ^ 64*h'.toNat ≤ 2 ^ 128 - 1:=by om
  have hpk_lt:(pkRootOf p z).toNat < 2 ^ 128 - 1:=by
   have:=Nat.mod_lt z.toNat (show 0 < 68056473384187692692674921486353642291 by dc);om
  have hEq:l'.toNat+2 ^ 64*h'.toNat+(2 ^ 128 - 1)*(q+5*(z.toNat / 2 ^ 128)) =
      (2 ^ 128 - 1)*(z.toNat / 68056473384187692692674921486353642291)+(pkRootOf p z).toNat:=by
   rw [hpk_val,Nat.mul_add];om
  clear_value s4
  generalize l'.toNat+2 ^ 64*h'.toNat=R at hEq hRle ⊢
  generalize (pkRootOf p z).toNat=pk at hEq hpk_lt ⊢
  generalize q+5*(z.toNat / 2 ^ 128)=X at hEq
  generalize z.toNat / 68056473384187692692674921486353642291=Q at hEq
  clear*- hEq hRle hpk_lt
  om
 by_cases hmax:(l' &&& h')+1#64=0#64
 · rw [if_pos hmax]
   have heq:=(test_max l' h').mp hmax
   have hpk0:pkRootOf p z=0#128:=BVE (by simp only [BVO];om)
   rw [hpk0];rfl
 · rw [if_neg hmax]
   have hne:=mt (test_max l' h').mpr hmax
   have hR:l'.toNat+2 ^ 64*h'.toNat=(pkRootOf p z).toNat:=by om
   have:=l'.isLt;have:=h'.isLt
   ext1 <;> apply BVE <;>
    simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,← hR] <;> om
set_option maxHeartbeats 4000000 in
theorem s54_kg_finish_safe (s:MachineState) (hpc:s.pc=S54_PC_kg_finish) (p:Node × Node)
    (hgp:s.getReg .x3=0x1000#64) (hs3:s.getReg .x19=0x50000#64) (hs5:s.getReg .x21=5#64)
    (hz8:s.getMem 0x1008#64=0#64) (hz48:s.getMem 0x1030#64=0#64) (hz56:s.getMem 0x1038#64=0#64)
    (hm40:s.getMem 0x50040#64=nodeLo0 p.1) (hm48:s.getMem 0x50048#64=nodeLo1 p.1)
    (hm60:s.getMem 0x50060#64=nodeLo0 p.2) (hm68:s.getMem 0x50068#64=nodeLo1 p.2)
    (hh1:nodeHiBit p.1=0) (hh2:nodeHiBit p.2=0) :
    SafeSimRun s54KgImage s (pkChainM p) 360 (fun t pk c =>
     fetch s54KgImage t=some (.base .ECALL) /\
     t.getReg .x5=1#64 /\ t.getReg .x10=0#64 /\ readBuffer t 32 16=pk /\
     Cost c 380 3):=by
 have hPre:=symRun_safe_sound s54FnPre
  (by have h:=CodeAt.sub codeAt_kg_finish 0 7 (by decide +kernel);rwa [BVZ] at h)
  s hpc (by
   simp only [Result.obligsSafe,s54FnPre.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,hs3];dc)
 set u1:=s54FnPre.res.toState s with hu1
 have r1:RegsPreserved [.x10,.x12,.x13,.x15,.x16] s u1:=SymState.regsPreserved rfl s _
 have m1:∀ a,u1.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
 obtain ⟨u2,st_c,pu2,ra2,ra2_a,rc,mc⟩ :=
  s54_call_safe (tgt:=S54_PC_hash_merge_m) (CodeAt.sub codeAt_kg_finish 7 1 (by decide +kernel)) rfl (by dc) u1 rfl
 have hhdr0:u2.getReg .x10=packHdr0 0 KIND_H_HT 3 0 8 0 0:=by
  rw [rc .x10 (by dc)]
  simp only [hu1,Result.toState,SGR,s54FnPre.res,RegFile.get,E.eval];dc
 have u1_12:u1.getReg .x12=nodeLo0 p.1:=by
  simp only [hu1,Result.toState,SGR,s54FnPre.res,RegFile.get,E.eval,BinOp.eval,hs3]
  exact hm40
 have u1_13:u1.getReg .x13=nodeLo1 p.1:=by
  simp only [hu1,Result.toState,SGR,s54FnPre.res,RegFile.get,E.eval,BinOp.eval,hs3]
  exact hm48
 have u1_15:u1.getReg .x15=nodeLo0 p.2:=by
  simp only [hu1,Result.toState,SGR,s54FnPre.res,RegFile.get,E.eval,BinOp.eval,hs3]
  exact hm60
 have u1_16:u1.getReg .x16=nodeLo1 p.2:=by
  simp only [hu1,Result.toState,SGR,s54FnPre.res,RegFile.get,E.eval,BinOp.eval,hs3]
  exact hm68
 have hM:=s54_hash_merge_m_safe u2 pu2 KIND_H_HT 3 0 8 0 p.1 p.2
  ((rc .x3 (by dc)).trans ((r1 .x3 (by dc)).trans hgp))
  ((mc _).trans ((m1 _).trans hz8)) ((mc _).trans ((m1 _).trans hz48)) ((mc _).trans ((m1 _).trans hz56))
  hh1 hh2 hhdr0
  ((rc .x12 (by dc)).trans u1_12)
  ((rc .x13 (by dc)).trans u1_13)
  ((rc .x15 (by dc)).trans u1_15)
  ((rc .x16 (by dc)).trans u1_16)
 unfold pkChainM wireHN
 refine SafeSimRun.steps_run (m:=11+341) (hPre.trans st_c) (SafeSimRun.bind_flat hM ?_) (by simp [s54FnPre.res] <;> om)
 rintro w0 a0 c0 ⟨pw0,w0_5,w0_10,w0_11,w0_12,wh0,wri0,w0_hdr,wz8,wz48,wz56,rw0,_,rfl⟩ _
 have pw0':w0.pc=KFN 8:=by rw [pw0,ra2_a];dc
 have w0_gp:w0.getReg .x3=0x1000#64:=(rw0 .x3 (by dc)).trans ((rc .x3 (by dc)).trans ((r1 .x3 (by dc)).trans hgp))
 have w0_s5:w0.getReg .x21=5#64:=(rw0 .x21 (by dc)).trans ((rc .x21 (by dc)).trans ((r1 .x21 (by dc)).trans hs5))
 have w0_a3:w0.getReg .x13=nodeLo1 p.1:=(rw0 .x13 (by dc)).trans ((rc .x13 (by dc)).trans u1_13)
 have w0_a5:w0.getReg .x15=nodeLo0 p.2:=(rw0 .x15 (by dc)).trans ((rc .x15 (by dc)).trans u1_15)
 have w0_a6:w0.getReg .x16=nodeLo1 p.2:=(rw0 .x16 (by dc)).trans ((rc .x16 (by dc)).trans u1_16)
 have hR1:=symRun_safe_sound s54FnRep1 (CodeAt.sub codeAt_kg_finish 8 22 (by decide +kernel)) w0 pw0' (by
  simp only [Result.obligsSafe,s54FnRep1.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,w0_10,w0_12,BVZ]
  dc)
 set w1:=s54FnRep1.res.toState w0 with hw1
 have rR1:RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16,.x20] w0 w1:=SymState.regsPreserved rfl w0 _
 have w1_5:w1.getReg .x5=0#64:=(rR1 .x5 (by dc)).trans w0_5
 have w1_10:w1.getReg .x10=0x1000#64:=(rR1 .x10 (by dc)).trans w0_10
 have w1_11:w1.getReg .x11=64#64:=(rR1 .x11 (by dc)).trans w0_11
 have w1_12:w1.getReg .x12=ADDR_HOUT:=(rR1 .x12 (by dc)).trans w0_12
 have w1_21:w1.getReg .x21=5#64:=(rR1 .x21 (by dc)).trans w0_s5
 have h1010:w0.getMem (0x1000#64+16#64)=nodeLo0 p.1:=wri0.1
 have w1_s4:w1.getReg .x20=W64 (pkSumOf p.1 p.2):=by
  simp only [hw1,Result.toState,SGR,s54FnRep1.res,RegFile.get,E.eval,BinOp.eval,
   w0_10,w0_a3,w0_a5,w0_a6,w0_s5,h1010]
  exact residue_sum p.1 p.2 hh1 hh2
 have w1_t1:w1.getReg .x6=packHdr0 0 (KIND_H_HT+KIND_REP) 3 0 8 0 0:=by
  simp only [hw1,Result.toState,SGR,s54FnRep1.res,RegFile.get,E.eval,BinOp.eval,
   w0_10,w0_gp,BVZ,w0_hdr];dc
 have hH0:w0.getMem ADDR_HOUT=a0.extractLsb' 0 64:=wh0 0 (by dc)
 have hH1:w0.getMem (ADDR_HOUT+8#64)=a0.extractLsb' 64 64:=wh0 1 (by dc)
 have hH2:w0.getMem (ADDR_HOUT+16#64)=a0.extractLsb' 128 64:=wh0 2 (by dc)
 have hH3:w0.getMem (ADDR_HOUT+24#64)=a0.extractLsb' 192 64:=wh0 3 (by dc)
 have hw1m:∀ j < 8,w1.getMem (0x1000#64+W64 (8*j)) =
     (fun w => if w=0 then packHdr0 TAG_CIRCUIT (KIND_H_HT+KIND_REP) 3 0 8 0 0
      else if w=1 then W64 0
      else if w=2 then a0.extractLsb' 0 64
      else if w=3 then a0.extractLsb' 64 64
      else if w=4 then a0.extractLsb' 128 64
      else if w=5 then a0.extractLsb' 192 64
      else 0) j:=by
  intro j hj
  interval_cases j <;>
   simp (config:={ decide:=true }) only [hw1,Result.toState,SGM,s54FnRep1.res,memEval,
    Addr.eval,E.eval,BinOp.eval,BVZ,w0_10,w0_12,w0_gp,w0_hdr,hH0,hH1,hH2,hH3,
    ↓reduceIte,Nat.reduceMul] <;>
   first | rfl | decide | exact wz8 | exact wz48 | exact wz56 | skip
 have hf1:fetch s54KgImage w1=some (.base .ECALL) :=
  (CodeAt.fetch_at codeAt_kg_finish 30 0x73#32 rfl w1 rfl).trans decode_ecall
 have hva1:hashArgumentsValid w1=true :=
  hashArgumentsValid_of w1 0x1000#64 ADDR_HOUT 1 w1_10 w1_11 w1_12 le_rfl (by dc) (by dc) (by dc) (by dc)
 have hsh1:SafeHash w1:=⟨Or.inl (by rw [w1_10,w1_11];dc),Or.inl (by rw [w1_12];dc)⟩
 have hq1:hashInput w1=wireHRep 3 0 0 8 0 a0:=by
  unfold wireHRep wireRep
  exact hashInput_eq_mkQuery w1 0x1000#64 1 le_rfl _ w1_10 w1_11 (by dc) (by dc) hw1m
 refine SafeSimRun.steps_run (m:=1+318) hR1 (SafeSimRun.bind_flat
  (SafeSimRun.of_hash hf1 w1_5 hva1 hsh1 hq1 ⟨by change S54_PC_kg_finish+W64 (4*30) ≠ _;dc,fun _ => w1_12⟩) ?_) (by simp [s54FnRep1.res] <;> om)
 rintro _ a1 _ ⟨rfl,rfl⟩ _
 set v1:=writeHash w1 a1 with hv1
 have hwp1:v1.pc=KFN 31:=by
  change w1.pc+4#64=_;rw [show w1.pc=KFN 30 from rfl];dc
 have v1_10:v1.getReg .x10=0x1000#64:=(writeHash_getReg ..).trans w1_10
 have v1_12:v1.getReg .x12=ADDR_HOUT:=(writeHash_getReg ..).trans w1_12
 have hR2:=symRun_safe_sound s54FnRep2 (CodeAt.sub codeAt_kg_finish 31 11 (by decide +kernel)) v1 hwp1 (by
  simp only [Result.obligsSafe,s54FnRep2.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,
   v1_10,v1_12,BVZ];dc)
 set w2:=s54FnRep2.res.toState v1 with hw2
 have rR2:RegsPreserved [.x6,.x7] v1 w2:=SymState.regsPreserved rfl _ _
 have w2_5:w2.getReg .x5=0#64:=(rR2 .x5 (by dc)).trans ((writeHash_getReg ..).trans w1_5)
 have w2_10:w2.getReg .x10=0x1000#64:=(rR2 .x10 (by dc)).trans v1_10
 have w2_11:w2.getReg .x11=64#64:=(rR2 .x11 (by dc)).trans ((writeHash_getReg ..).trans w1_11)
 have w2_12:w2.getReg .x12=ADDR_HOUT:=(rR2 .x12 (by dc)).trans v1_12
 have w2_20:w2.getReg .x20=W64 (pkSumOf p.1 p.2) :=
  (rR2 .x20 (by dc)).trans ((writeHash_getReg ..).trans w1_s4)
 have w2_21:w2.getReg .x21=5#64:=(rR2 .x21 (by dc)).trans ((writeHash_getReg ..).trans w1_21)
 have v1_t1:v1.getReg .x6=packHdr0 0 (KIND_H_HT+KIND_REP) 3 0 8 0 0:=(writeHash_getReg ..).trans w1_t1
 have v1_11:v1.getReg .x11=64#64:=(writeHash_getReg ..).trans w1_11
 have hv1w:=writeHash_getMem_words w1 a1
 rw [w1_12] at hv1w
 have hv1_ne:∀ a:Word,a.toNat < 0x1040 -> v1.getMem a=w1.getMem a:=by
  intro a ha
  refine writeHash_getMem_ne w1 a1 a ?_ ?_ ?_ ?_ <;> rw [w1_12] <;> rintro rfl <;> revert ha <;> dc
 have hw1z:w1.getMem 0x1008#64=0#64 /\ w1.getMem 0x1030#64=0#64 /\ w1.getMem 0x1038#64=0#64 :=
  ⟨by simpa using hw1m 1 (by dc),by simpa using hw1m 6 (by dc),by simpa using hw1m 7 (by dc)⟩
 have hv1z:v1.getMem 0x1008#64=0#64 /\ v1.getMem 0x1030#64=0#64 /\ v1.getMem 0x1038#64=0#64 :=
  ⟨(hv1_ne _ (by dc)).trans hw1z.1,(hv1_ne _ (by dc)).trans hw1z.2.1,(hv1_ne _ (by dc)).trans hw1z.2.2⟩
 have hw2m:∀ j < 8,w2.getMem (0x1000#64+W64 (8*j)) =
     (fun w => if w=0 then packHdr0 TAG_CIRCUIT (KIND_H_HT+KIND_REP) 3 0 8 1 0
      else if w=1 then W64 0
      else if w=2 then a1.extractLsb' 0 64
      else if w=3 then a1.extractLsb' 64 64
      else if w=4 then a1.extractLsb' 128 64
      else if w=5 then a1.extractLsb' 192 64
      else 0) j:=by
  intro j hj
  interval_cases j <;>
   simp (config:={ decide:=true }) only [hw2,Result.toState,SGM,s54FnRep2.res,memEval,
    Addr.eval,E.eval,BinOp.eval,BVZ,v1_10,v1_11,v1_12,v1_t1,hv1w.1,hv1w.2.1,hv1w.2.2.1,
    hv1w.2.2.2,↓reduceIte,Nat.reduceMul] <;>
   skip
  exacts [hv1z.1,hv1w.1,hv1w.2.1,hv1w.2.2.1,hv1w.2.2.2,hv1z.2.1,hv1z.2.2]
 have hf2:fetch s54KgImage w2=some (.base .ECALL) :=
  (CodeAt.fetch_at codeAt_kg_finish 42 0x73#32 rfl w2 rfl).trans decode_ecall
 have hva2:hashArgumentsValid w2=true :=
  hashArgumentsValid_of w2 0x1000#64 ADDR_HOUT 1 w2_10 w2_11 w2_12 le_rfl (by dc) (by dc) (by dc) (by dc)
 have hsh2:SafeHash w2:=⟨Or.inl (by rw [w2_10,w2_11];dc),Or.inl (by rw [w2_12];dc)⟩
 have hq2:hashInput w2=wireHRep 3 0 0 8 1 a1:=by
  unfold wireHRep wireRep
  exact hashInput_eq_mkQuery w2 0x1000#64 1 le_rfl _ w2_10 w2_11 (by dc) (by dc) hw2m
 refine SafeSimRun.steps_run (m:=1+306) hR2 (SafeSimRun.bind_flat
  (SafeSimRun.of_hash hf2 w2_5 hva2 hsh2 hq2 ⟨by change S54_PC_kg_finish+W64 (4*42) ≠ _;dc,fun _ => w2_12⟩) ?_) (by simp [s54FnRep2.res] <;> om)
 rintro _ a2 _ ⟨rfl,rfl⟩ _
 set v2:=writeHash w2 a2 with hv2
 have hwp2:v2.pc=KFN 43:=by
  change w2.pc+4#64=_;rw [show w2.pc=KFN 42 from rfl];dc
 have v2_12:v2.getReg .x12=ADDR_HOUT:=(writeHash_getReg ..).trans w2_12
 have v2_20:v2.getReg .x20=W64 (pkSumOf p.1 p.2):=(writeHash_getReg ..).trans w2_20
 have v2_21:v2.getReg .x21=5#64:=(writeHash_getReg ..).trans w2_21
 have hv2w:=writeHash_getMem_words w2 a2
 rw [w2_12] at hv2w
 obtain ⟨hA0,hA1,hA2,hA3⟩:=hv2w
 have hv2:∀ i:Nat,v2.getMem (ADDR_HOUT+W64 (8*(i%4)))=limb a2 i:=by
  intro i
  unfold limb
  have h:=Nat.mod_lt i (show 0<4 by dc)
  generalize i%4=j at h ⊢
  interval_cases j
  · exact hA0
  · exact hA1
  · exact hA2
  · exact hA3
 have hStart:=symRun_safe_sound fStart (CodeAt.sub codeAt_kg_finish 43 1 (by dc)) v2 hwp2 trivial
 obtain ⟨u,q,run,pc,val⟩:=foldLoop a2 20 (by dc) le_rfl (fStart.res.toState v2) rfl rfl v2_12 hv2
 have h5:v2.getReg .x5=0#64:=(writeHash_getReg ..).trans w2_5
 change (u.getReg .x20).toNat+2^64*(u.getReg .x5).toNat+(2^128-1)*q =
  (v2.getReg .x20).toNat+2^64*(v2.getReg .x5).toNat+total a2 20 at val
 rw [h5,v2_20,BitVec.toNat_zero,Nat.mul_zero,Nat.add_zero] at val
 have chk:=symRun_safe_sound s54FnFold (CodeAt.sub codeAt_kg_finish 55 3 (by dc)) u pc trivial
 have hF:SafeSteps s54KgImage v2 224 224 (s54FnFold.res.toState u):=(hStart.trans run).trans chk
 set w3:=s54FnFold.res.toState u
 have heq_regs:(if (w3.getReg .x20 &&& w3.getReg .x5)+1#64=0#64 then (0#64,0#64)
     else (w3.getReg .x20,w3.getReg .x5)) =
     ((pkRootOf p a2).extractLsb' 0 64,(pkRootOf p a2).extractLsb' 64 64):=by
  exact s54_fused_pk_math p a2 _ _ q val
 have w3_t1:w3.getReg .x6=(w3.getReg .x20 &&& w3.getReg .x5)+1#64:=rfl
 have pw3e:w3.pc=if (w3.getReg .x6 != 0#64) then KFN 60 else KFN 58:=rfl
 obtain ⟨w4,k4,c4,hk4,hc4,st4,pw4,w4_13,w4_14⟩ :
     ∃ w4 k4 c4,k4 ≤ 2 /\ c4 ≤ 2 /\ SafeSteps s54KgImage w3 k4 c4 w4 /\ w4.pc=KFN 60 /\
      w4.getReg .x20=(pkRootOf p a2).extractLsb' 0 64 /\
      w4.getReg .x5=(pkRootOf p a2).extractLsb' 64 64:=by
  by_cases hmax:(w3.getReg .x20 &&& w3.getReg .x5)+1#64=0#64
  · rw [if_pos hmax] at heq_regs
    have h6:w3.getReg .x6=0#64:=w3_t1.trans hmax
    have pw3:w3.pc=KFN 58:=by rw [pw3e,h6];rfl
    have hZ:=symRun_safe_sound s54FnZero (CodeAt.sub codeAt_kg_finish 58 2 (by decide +kernel)) w3 pw3
     (by simp [Result.obligsSafe,s54FnZero.res,Oblig.allSafe])
    exact ⟨_,_,_,by dc,by dc,hZ,rfl,
     by rw [← (Prod.mk.inj heq_regs).1];rfl,by rw [← (Prod.mk.inj heq_regs).2];rfl⟩
  · rw [if_neg hmax] at heq_regs
    have h6:w3.getReg .x6 ≠ 0#64:=by rw [w3_t1];exact hmax
    have pw3:w3.pc=KFN 60:=by rw [pw3e,if_pos (bne_iff_ne.mpr h6)]
    exact ⟨w3,0,0,le_of_lt (by dc),le_of_lt (by dc),SafeSteps.refl _,pw3,
     congrArg Prod.fst heq_regs,congrArg Prod.snd heq_regs⟩
 have hOut:=symRun_safe_sound s54FnOut (CodeAt.sub codeAt_kg_finish 60 4 (by decide +kernel)) w4 pw4 (by
  simp only [Result.obligsSafe,s54FnOut.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval] <;> dc)
 set z:=s54FnOut.res.toState w4 with hz
 refine (SafeSimRun.of_steps_val (pkRootOf p a2) ((hF.trans st4).trans hOut)).conseq
  (by simp only [s54FnOut.res] <;> om) ?_
 rintro t pk c ⟨rfl,rfl,rfl⟩ _
 refine ⟨(CodeAt.fetch_at codeAt_kg_finish 64 0x73#32 rfl z rfl).trans decode_ecall,
  rfl,rfl,KeygenTopP.read_pk z (pkRootOf p a2) ?_ ?_,?_⟩
 · simp (config:={ decide:=true }) only [hz,Result.toState,SGM,s54FnOut.res,memEval,
    Addr.eval,E.eval,BinOp.eval,BVZ,w4_13,w4_14,↓reduceIte]
 · simp (config:={ decide:=true }) only [hz,Result.toState,SGM,s54FnOut.res,memEval,
    Addr.eval,E.eval,BinOp.eval,BVZ,w4_13,w4_14,↓reduceIte]
 · have hb:∀ j x,(wireHRep 3 0 0 8 j x).blocks=1:=fun _ _ => rfl
   have e1:s54FnPre.res.steps=7 /\ s54FnPre.res.cycles=7:=by dc
   have e2:s54FnRep1.res.steps=22 /\ s54FnRep1.res.cycles=31:=by dc
   have e3:s54FnRep2.res.steps=11 /\ s54FnRep2.res.cycles=11:=by dc
   have e5:s54FnOut.res.steps=4 /\ s54FnOut.res.cycles=4:=by dc
   simp only [Cost,ExecCost.add,hb,e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,e5.1,e5.2]
   om
def S54FinishSpec:Prop :=
 ∀ (s:MachineState) (p:Node × Node),
  s.pc=S54_PC_kg_finish -> s.getReg .x3=0x1000#64 ->
  s.getReg .x19=0x50000#64 -> s.getReg .x21=5#64 ->
  s.getMem 0x1008#64=0#64 -> s.getMem 0x1030#64=0#64 -> s.getMem 0x1038#64=0#64 ->
  s.getMem 0x50040#64=nodeLo0 p.1 -> s.getMem 0x50048#64=nodeLo1 p.1 ->
  s.getMem 0x50060#64=nodeLo0 p.2 -> s.getMem 0x50068#64=nodeLo1 p.2 ->
  nodeHiBit p.1=0 -> nodeHiBit p.2=0 ->
  SafeSimRun s54KgImage s (pkChainM p) 360 (fun t pk c =>
   fetch s54KgImage t=some (.base .ECALL) /\ t.getReg .x5=1#64 /\ t.getReg .x10=0#64 /\
   readBuffer t 32 16=pk /\ Cost c 380 3)
theorem s54_finish_spec:S54FinishSpec :=
 fun s p hpc hgp hs3 hs5 hz8 hz48 hz56 h40 h48 h60 h68 hh1 hh2 =>
  s54_kg_finish_safe s hpc p hgp hs3 hs5 hz8 hz48 hz56 h40 h48 h60 h68 hh1 hh2
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
section
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top
abbrev KG_SR_STEPS:Nat:=1000000000
abbrev KG_SR_BL:Nat:=2000000
def KG_STEPS:Nat:=(5390+S54Dec.msTrace.res.steps)+1080000000+KG_SR_STEPS+360
def KG_BL:Nat:=380854+KG_SR_BL+3
def S54MsSpec2:Prop :=
 ∀ (seed:BitVec 128) (lv:List (List Node) × Active) (s:MachineState),
  Out (htLeavesM seed 3 0 none) lv ->
  s.pc=S54_PC_ms_search -> s.getReg .x2=0xfffd30#64 -> s.getReg .x3=0x1000#64 ->
  S54MsTabAt s 0xfffd30#64 -> TipStaged128 s lv.1 -> s.getMem 0x1008#64=0#64 ->
  s.getMem 0x1030#64=0#64 -> s.getMem 0x1038#64=0#64 ->
  (∀ a:Word,0x50000 ≤ a.toNat -> a.toNat < 0x70000 -> s.getMem a=0#64) ->
  (∀ a:Word,0x7ce00 ≤ a.toNat -> a.toNat < 0xfffcb8 -> s.getMem a=0#64) ->
  SafeSimRun s54KgImage s (searchP (htCtx 3 0 lv.1) (htShape 3) (htHeight 3)) KG_SR_STEPS
   (fun t top c =>
    t.pc=S54_PC_kg_finish /\ t.getReg .x3=0x1000#64 /\
    t.getReg .x19=0x50000#64 /\ t.getReg .x21=5#64 /\
    t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
    t.getMem 0x50040#64=nodeLo0 ((top.map nodesOf).getD (0,0)).1 /\
    t.getMem 0x50048#64=nodeLo1 ((top.map nodesOf).getD (0,0)).1 /\
    t.getMem 0x50060#64=nodeLo0 ((top.map nodesOf).getD (0,0)).2 /\
    t.getMem 0x50068#64=nodeLo1 ((top.map nodesOf).getD (0,0)).2 /\
    nodeHiBit ((top.map nodesOf).getD (0,0)).1=0 /\
    nodeHiBit ((top.map nodesOf).getD (0,0)).2=0 /\
    c.blocks ≤ KG_SR_BL)
theorem s54_all_run_safe_of_search (hMS:S54MsSpec2) (hF:S54FinishSpec) (sk:SecretKey) :
    SafeSimRun s54KgImage (natKgInit sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
     fetch s54KgImage t=some (.base .ECALL) /\ t.getReg .x5=1#64 /\ t.getReg .x10=0#64 /\
     readBuffer t 32 16=pk /\ c.blocks ≤ KG_BL):=by
 obtain ⟨u0,hs0,hpc0,hsp0,hgp0,_,hseed0,htab0,hro0,hr0,hr1,hzlo,hzhi⟩:=s54Kg_start sk
 have hTree0:=s54_ht_tree_safe sk u0 hpc0 hsp0 hgp0 hseed0 htab0 hro0 hr0 hr1 hzlo hzhi
 have hTree:SafeSimRun s54KgImage u0 (htLeavesM (skSeedOf sk) 3 0 none) 1080000000
     (fun u lv k =>
      (u.pc=S54_PC_ms_search /\ u.getReg .x2=0xfffd30#64 /\ u.getReg .x3=0x1000#64 /\
      S54MsTabAt u 0xfffd30#64 /\ TipStaged128 u lv.1 /\ u.getMem 0x1008#64=0#64 /\
      u.getMem 0x1030#64=0#64 /\ u.getMem 0x1038#64=0#64 /\
      (∀ a:Word,0x50000 ≤ a.toNat -> a.toNat < 0x70000 -> u.getMem a=0#64) /\
      (∀ a:Word,0x7ce00 ≤ a.toNat -> a.toNat < 0xfffcb8 -> u.getMem a=0#64) /\
      Cost k 1595000000 380854) /\ Out (htLeavesM (skSeedOf sk) 3 0 none) lv) :=
  SafeSimRun0.conseq hTree0 le_rfl fun _ _ _ h _ => ⟨h,h.2⟩
 unfold keygenIdealS htTreeS
 simp only [bind_assoc,pure_bind]
 refine SafeSimRun.steps_run (m:=1080000000+(KG_SR_STEPS+360)) hs0 ?_ (by unfold KG_STEPS;om)
 refine SafeSimRun.bind_flat hTree ?_
 rintro u1 lv c1 ⟨⟨p1,sp1,gp1,tab1,stg1,z1,z30,z38,za,zb,hc1⟩,hout⟩ _
 have hSearch:=hMS (skSeedOf sk) lv u1 hout p1 sp1 gp1 tab1 stg1 z1 z30 z38 za zb
 refine SafeSimRun.bind_flat hSearch ?_
 rintro u2 top c2 ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,hc2⟩ _
 have hFin:=hF u2 _ f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
 refine hFin.conseq le_rfl ?_
 rintro t pk c3 ⟨hf,h5,h10,hpk,hc3⟩ _
 refine ⟨hf,h5,h10,hpk,?_⟩
 simp only [ExecCost.add,KG_BL]
 have:=hc1.2;have:=hc3.2
 om
theorem emu_kg_limit:emuKgCycles KG_STEPS KG_BL < CYCLE_LIMIT:=by
 unfold emuKgCycles KG_STEPS KG_BL CYCLE_LIMIT ORACLE_QUERY_RISCV_CYCLES
 dc
def images69' (sg:Image):Program -> Image
 | .keygen => emuKeygenImage
 | .sign => sg
 | .verify => Survive.verifyImage
theorem keygen_byteSize' (sg:Image):(images69' sg .keygen).byteSize=2556:=emuKeygen_byteSize
theorem keygen_extent' :
    emuKeygenImage.code.length=147 /\ emuKeygenImage.data.length=1968 /\
    dataBase emuKeygenImage=0xfff850 :=
 ⟨emuKeygen_codeLen,emuKeygen_dataLen,emuKeygen_dataBase⟩
theorem keygen_valid':emuKeygenImage.Valid Red.Sizes69 layout69 :=
 ⟨emuKeygen_byteSize.trans_lt (by dc),by unfold LayoutValid;rw [emuKeygen_dataBase];decide⟩
theorem keygen_ok_of' (hMS:S54MsSpec2) (hF:S54FinishSpec)
    (imgs:Program -> Image) (code:imgs .keygen=emuKeygenImage) :
    ProgOkP layout69 imgs .keygen :=
 emu_keygen_ok_of_guest emu_kg_limit (s54_all_run_safe_of_search hMS hF) imgs code
theorem keygen_ok_of (hMS:S54MsSpec2) (hF:S54FinishSpec) (sg:Image) :
    Top.ProgOkP layout69 (images69' sg) .keygen :=
 keygen_ok_of' hMS hF (images69' sg) rfl
theorem keygen_ok_of_search (hMS:S54MsSpec2) (sg:Image) :
    Top.ProgOkP layout69 (images69' sg) .keygen :=
 keygen_ok_of hMS s54_finish_spec sg
theorem s54_ms_spec2:S54MsSpec2:=Srch.s54_ms_search_safe
theorem keygen_ok (sg:Image):Top.ProgOkP layout69 (images69' sg) .keygen :=
 keygen_ok_of_search s54_ms_spec2 sg
end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
