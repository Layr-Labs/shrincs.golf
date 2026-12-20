import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
local notation "ED"=>BitVec.ofNat 64
local notation "EK"=>BitVec.ofNat 32
local notation "F7"=>RiscvZkvm.Rv64.MachineState
local notation "GB"=>ShrincsGolfCandidate.S2795.Machine.Base.RegsPreserved
local notation "HJ"=>ShrincsGolfCandidate.M167_2832.Machine.Rv.CodeAt
local notation "HM"=>ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
local notation "HX"=>ShrincsGolfCandidate.S2795.Machine.Base.SymState.regsPreserved
local notation "IS"=>BitVec.eq_of_toNat_eq
local notation "IT"=>BitVec.add_zero
local notation "IU"=>ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_add
local notation "IZ"=>BitVec.toNat_ofNat
local notation "JG"=>ShrincsGolf.MEMORY_BYTES
section E1SrLink
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
variable {image : Image} {b : Word} {T : Tab}
namespace Row
def qLq (b : Word) : Word:=if b=SG_PC_ms_search then SG_PC_ms_fix else KG_PC_ms_fix
def Hop (image : Image) (b : Word) (j p : Nat) : Prop :=
 ∀ s : F7,s.pc=ad b j→Steps image s 1 1 (s.setPC (ad (qLq b) p))
theorem hopAt {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {d : BitVec 21}
  (hc : HJ image a code) (hw : code[j]? = some w)
  (hd : decodeInstruction w=some (.base (.JAL .x0 d)))
  (s : F7) (hp : s.pc=ad a j) (hz : ad a j+signExtend21 d=z) :
  Steps image s 1 1 (s.setPC z):=by
 have st:=ShrincsGolfCandidate.S2795.Machine.MemPreds.Steps.of_j ((CodeAt.fetch_at hc j w hw s hp).trans hd)
 rwa [hp,hz] at st
macro "hopProof" hc:ident j:num z:num : tactic => `(tactic| (
 intro s hp
 have h:=($hc).htip
 rw [← show 396 + $j = $z from rfl,← adAdd] at hp
 rcases ($hc).site with hsite | hsite <;> rw [hsite] at h hp ⊢ <;>
  exact hopAt (j := $j) h rfl rfl s hp rfl))
theorem capHop (hc : SrShared image b) : Hop image b 411 6:=by hopProof hc 15 411
theorem enter {a : Word} {code : List (BitVec 32)} {i j p : Nat} {w : BitVec 32}
   {d : BitVec 21} {r : Reg} (hc : HJ image a code) (hw : code[i]? = some w)
   (hd : decodeInstruction w=some (.base (.JAL r d))) (hr : r = .x1∨r = .x7)
   (jump : Hop image b j p) (e : ad a i+signExtend21 d=ad b j)
   (s : F7) (hp : s.pc=ad a i) :
   ∃ t,Steps image s 2 2 t∧t.pc=ad (qLq b) p∧t.getReg r=ad a (i+1) ∧
    GB [r] s t ∧ ∀ x,t.getMem x=s.getMem x:=by
 have hf:=(CodeAt.fetch_at hc i w hw s hp).trans hd
 have hs : ordinaryStep s (.base (.JAL r d)) =
    some ((s.setReg r (s.pc+4#64)).setPC (s.pc+signExtend21 d)):=by
   simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr]
 refine ⟨_,(Steps.step hf hs (Steps.refl _)).trans (jump _ ((congrArg (· + signExtend21 d) hp).trans e)),rfl, ?_, ?_,fun _ => by rcases hr with rfl | rfl <;> rfl⟩
 · rw [← adAdd a i 1,← hp];rcases hr with rfl | rfl <;> rfl
 · intro k hk
   simp only [List.mem_singleton] at hk
   rcases hr with rfl | rfl <;> cases k <;> first | rfl | exact absurd rfl hk
structure Path (image : Image) (b : Word) (n p : Nat) (cl : List Reg) (s t : F7) : Prop where
 run : Run image s t n
 pc : t.pc=ad b p
 regs : GB cl s t
theorem Path.keep {n p : Nat} {cl : List Reg} {s t : F7} (h : Path image b n p cl s t)
 (r : Reg) (hr : r ∉ cl:=by decide) : t.getReg r=s.getReg r:=h.regs r hr
theorem seq {s t u : F7} {n m : Nat} (a : Run image s t n) (d : Run image t u m) :
  Run image s u (n+m):=by
 obtain ⟨i,j,h,k,x⟩:=a
 obtain ⟨l,o,f,g,y⟩:=d
 exact ⟨_,_,Nat.add_le_add h f,Nat.add_le_add k g,x.trans y⟩
theorem Path.trans {n m p q : Nat} {c₁ c₂ : List Reg} {s t u : F7}
  (h₁ : Path image b n p c₁ s t) (h₂ : Path image b m q c₂ t u) (c : List Reg)
  (k₁ : ∀ r ∈ c₁,r ∈ c:=by decide) (k₂ : ∀ r ∈ c₂,r ∈ c:=by decide) :
  Path image b (n+m) q c s u :=
 ⟨seq h₁.run h₂.run,h₂.pc,h₁.regs.trans h₂.regs k₁ k₂⟩
theorem loadCall {a : Word} {code : List (BitVec 32)} {i j p k off : Nat} {w : BitVec 32}
  {d : BitVec 21} {r : Reg} {f : Nat→Nat→Word→Word}
  (ca : HJ image a code) (hw : code[i]? = some w)
  (hd : decodeInstruction w=some (.base (.JAL .x1 d))) (jump : Hop image b j p)
  (e : ad a i+signExtend21 d=ad b j) (body : Load image (qLq b) p r off k f)
  {s : F7} (hp : s.pc=ad a i) (hm : Ok (s.getReg .x9+ED off)) :
  ∃ t,Path image a (2+k) (i+1) [.x1,r] s t∧(∀ x,t.getMem x=s.getMem x) ∧
   t.getReg r=f (s.getReg .x20).toNat (s.getReg .x8).toNat (s.getMem (s.getReg .x9+ED off)):=by
 obtain ⟨u,h,pc,ra,g,m⟩:=enter ca hw hd (Or.inl rfl) jump e s hp
 obtain ⟨t,z,pt,l,n,v⟩:=body u pc (by rwa [g _ (by decide)])
 exact ⟨t,⟨seq (n:=2) ⟨2,2,le_rfl,le_rfl,h⟩ z,by rw [pt,ra,adEven ca],g.trans l (by simp) (by simp)⟩,
  fun x => (n x).trans (m x),by rw [v,g .x20 (by decide),g .x8 (by decide),m,g .x9 (by decide)]⟩
end Row
theorem or_fld {w : Word} {f v : Nat} (hf : f=32∨f=48) (hv : v < 2 ^ 16) (h : w.toNat / 2 ^ f % 2 ^ 16=0) : (w ||| ED v <<< f).toNat=w.toNat+2 ^ f*v:=by
 have e : (ED v <<< f : Word).toNat=2 ^ f*v:=by
  rw [BitVec.toNat_shiftLeft,HM (by omega),Nat.shiftLeft_eq,Nat.mul_comm,Nat.mod_eq_of_lt]
  rcases hf with rfl | rfl <;> omega
 have a0 : w &&& ED v <<< f=0#64:=by
  apply IS
  rw [BitVec.toNat_and,e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show (0#64 : Word).toNat=0 from rfl,Nat.zero_testBit,Nat.testBit_two_pow_mul]
  by_cases c : f≤ i
  · by_cases c' : i - f < 16
    · have:=congrArg (fun n => n.testBit (i - f)) h
      simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.zero_testBit,c',decide_true,Bool.true_and] at this
      rw [show i=i - f+f by omega,this,Bool.false_and]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega : 16≤ i - f))),Bool.and_false,Bool.and_false]
  · simp [c]
 rw [← BitVec.add_eq_or_of_and_eq_zero _ _ a0,BitVec.toNat_add,e,Nat.mod_eq_of_lt]
 have:=w.isLt
 rcases hf with rfl | rfl <;> omega
theorem hd1_lt {l : List Nat} {n : Nat} (h : ∀ k ∈ l,k < n) : hd1 l≤n:=by
 cases l with
 | nil => exact Nat.zero_le _
 | cons k l => exact h k List.mem_cons_self
theorem chain_snoc {f : Nat} {s t : F7} {eb j : Nat} : ∀ {l : List Nat},l.Nodup→Chain f s eb l→fld f t eb j=0→(∀ k ∈ l,fld f t eb k=if l.getLast? = some k then j+1 else fld f s eb k) →
    Chain f t eb (l ++ [j])
  | [],_,_,h0,_ => ⟨h0,trivial⟩
  | [k],_,_,h0,h => ⟨by rw [h k List.mem_cons_self];simp [hd1],h0,trivial⟩
  | k :: k' :: l,hn,hc,h0,h => by
      have hn':=List.nodup_cons.mp hn
      have hl : (k :: k' :: l).getLast? = (k' :: l).getLast? := List.getLast?_cons_cons
      refine ⟨?_,chain_snoc hn'.2 hc.2 h0 fun z hz => by rw [h z (List.mem_cons_of_mem _ hz),hl]⟩
      rw [h k List.mem_cons_self,hl,if_neg (fun e => hn'.1 (List.mem_of_getLast? e))]
      exact hc.1
theorem qLv {bt x j : Nat} {es : List PEnt} {L : List Nat} : inB bt es (L ++ [j]) x=if (es.getD j default).v.toNat % 2 ^ bt=x then inB bt es L x ++ [j] else inB bt es L x:=by
 unfold inB
 rw [List.filter_append,List.filter_cons,List.filter_nil]
 by_cases c : (es.getD j default).v.toNat % 2 ^ bt=x
 · rw [if_pos c,if_pos (by simpa using c)]
 · rw [if_neg c,if_neg (by simpa using c),List.append_nil]
structure Lnk (f B eb bt n j x : Nat) (l : List Nat) (s t : F7) : Prop where
 bw : t.getMem (ED (B+8*x))=ED (hd1 (l ++ [j])+2 ^ 32*(j+1))
 bo : ∀ y < 2 ^ bt,y≠x→t.getMem (ED (B+8*y))=s.getMem (ED (B+8*y))
 v0 : ∀ k < n,t.getMem (ED (eb+24*k))=s.getMem (ED (eb+24*k))
 v1 : ∀ k < n,t.getMem (ED (eb+24*k+8))=s.getMem (ED (eb+24*k+8))
 v2 : ∀ k < n,lw t eb k=lw s eb k+if l.getLast? = some k then 2 ^ f*(j+1) else 0
theorem Lnk.spec {f B eb bt j : Nat} {es : List PEnt} {L : List Nat} {s t : F7} (h : Lnk f B eb bt es.length j ((es.getD j default).v.toNat % 2 ^ bt) (inB bt es L ((es.getD j default).v.toNat % 2 ^ bt)) s t)
    (hf : f=32∨f=48) (hE : EntsAt s eb es) (h16 : es.length < 2 ^ 16) (hj : j < es.length) (hL : ∀ k ∈ L,k < es.length) (hn : L.Nodup) (hjL : j ∉ L) (h0 : fld f s eb j=0)
    (hB : Bkts f s B eb bt es L) :
    EntsAt t eb es∧Bkts f t B eb bt es (L ++ [j])∧(∀ g,g=32∨g=48→g≠f→SameF g s t eb es.length) ∧ ∀ k < es.length,k ∉ L→fld f t eb k=fld f s eb k:=by
  generalize hx : (es.getD j default).v.toNat % 2 ^ bt=x at *
  have hx2 : x < 2 ^ bt:=by rw [← hx];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have inL : ∀ {y k},k ∈ inB bt es L y→k ∈ L:=fun hk => (List.mem_filter.mp hk).1
  obtain ⟨-,hC⟩:=hB x hx2
  have last0 : ∀ {l : List Nat} {k},Chain f s eb l→l.getLast? = some k→fld f s eb k=0:=by
    intro l
    induction l with
    | nil => intro k _ h;simp at h
    | cons a l ih =>
      intro k hc hk
      cases l with
      | nil => simp at hk;rw [← hk];exact hc.1
      | cons a' l => rw [List.getLast?_cons_cons] at hk;exact ih hc.2 hk
  have lt64 : ∀ k,lw s eb k < 2 ^ 64:=fun k => (s.getMem _).isLt
  have key : ∀ k < es.length,lw t eb k % 2 ^ 32=lw s eb k % 2 ^ 32∧(∀ g,g=32∨g=48→g≠f→fld g t eb k=fld g s eb k) ∧
      fld f t eb k=if (inB bt es L x).getLast? = some k then j+1 else fld f s eb k:=by
    intro k hk
    have e:=h.v2 k hk
    by_cases c : (inB bt es L x).getLast? = some k
    · rw [if_pos c] at e ⊢
      have z:=last0 hC c
      have l64:=lt64 k
      unfold fld at z ⊢
      rw [e]
      rcases hf with rfl | rfl
      · exact ⟨by omega, fun g hg hne => by obtain rfl : g = 48 := by omega
                                            omega, by omega⟩
      · exact ⟨by omega, fun g hg hne => by obtain rfl : g = 32 := by omega
                                            omega, by omega⟩
    · rw [if_neg c,Nat.add_zero] at e
      rw [if_neg c];unfold fld;rw [e];exact ⟨rfl,fun _ _ _ => rfl,rfl⟩
  have notlast : ∀ k,k ∉ inB bt es L x→(inB bt es L x).getLast? ≠ some k:=fun k hk e => hk (List.mem_of_getLast? e)
  refine ⟨fun k hk => ?_,fun y hy => ?_,fun g hg hne k hk => (key k hk).2.1 g hg hne,fun k hk hkL => ?_⟩
  · obtain ⟨⟨a1,a2,a3⟩,a4,a5⟩:=hE k hk
    exact ⟨⟨(h.v0 k hk).trans a1,(h.v1 k hk).trans a2,a3⟩,(key k hk).1.trans a4,a5⟩
  · rw [qLv,hx]
    by_cases c : x=y
    · subst c
      rw [if_pos rfl]
      refine ⟨by rw [h.bw,List.reverse_append];rfl,chain_snoc (hn.filter _) hC ?_ fun k hk => (key k (hL k (inL hk))).2.2⟩
      rw [(key j hj).2.2,if_neg (notlast j (fun e => hjL (inL e)))];exact h0
    · rw [if_neg c]
      refine ⟨(h.bo y hy (Ne.symm c)).trans (hB y hy).1,(hB y hy).2.congr fun k hk => ?_⟩
      rw [(key k (hL k (inL hk))).2.2,if_neg (notlast k (fun e => c ?_))]
      have e1:=(List.mem_filter.mp hk).2
      have e2:=(List.mem_filter.mp e).2
      simp only [beq_iff_eq] at e1 e2
      omega
  · rw [(key k hk).2.2,if_neg (notlast k (fun e => hkL (inL e)))]
theorem two_halves {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : ED x ||| ED y <<< 32=ED (x+2 ^ 32*y):=by
 apply IS
 rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,HM (by omega),HM (by omega),HM (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
  Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt hx];omega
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
shrincs_block rd1:=symRun {noAlias:=true} (CODE_ms_read.take 2) 0x1000#64 2
shrincs_block rd2:=symRun {} ((CODE_ms_read.drop 3).take 2) 0x1000#64 2
shrincs_block rd4:=symRun {} ((CODE_ms_read.drop 6).take 1) 0x1000#64 1
theorem NodeK.congr {s t : F7} {i rd : Nat} {es : List PEnt} (h : NodeK T s i rd es) (h0 : t.getMem (ED (Tab.sa i))=s.getMem (ED (Tab.sa i)))
  (h1 : Eqr s t (T.eb i) (T.eb i+24*es.length)) (h2 : Eqr s t (T.lb i) (T.lb i+8*2 ^ T.bt i)) : NodeK T t i rd es :=
 ⟨h0.trans h.cnt,h.room,h.le,h.ents.congr h1,fun j hj hr => (fld_congr h1 hj).trans (h.nx j hj hr),h.bk.congr h1 h2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) h.le⟩
theorem apart {x y x' y' : Nat} (h : ∀ a,x≤a→a < y→x'≤a→a < y'→False) (h1 : x < y) (h2 : x' < y') : y≤x'∨y'≤x:=by
 by_contra c
 rcases Nat.le_total x x' with k | k
 · exact h x' k (by omega) le_rfl h2
 · exact h x le_rfl h1 k (by omega)
theorem sib (h : TabOK T) {i : Nat} (h1 : 1≤ i) (h2 : i < T.tip0) (st : Nat) :
   T.Nd (2*i+st % 2)∧T.Nd (2*i+(st+1) % 2)∧(2*i+(st+1) % 2).log2=(2*i+st % 2).log2∧T.bt (2*i+(st+1) % 2)=T.bt (2*i+st % 2) ∧
    ED (2*i+st % 2) ^^^ 1#64=ED (2*i+(st+1) % 2) ∧
    (T.eb (2*i+st % 2)+24*T.room (2*i+st % 2)≤T.eb (2*i+(st+1) % 2)∨T.eb (2*i+(st+1) % 2)+24*T.room (2*i+(st+1) % 2)≤T.eb (2*i+st % 2)) ∧
    (T.lb (2*i+st % 2)+8*2 ^ T.bt (2*i+st % 2)≤T.lb (2*i+(st+1) % 2)∨T.lb (2*i+(st+1) % 2)+8*2 ^ T.bt (2*i+(st+1) % 2)≤T.lb (2*i+st % 2)):=by
 have m1:=Nat.mod_lt st (by omega : 0 < 2)
 have m2:=Nat.mod_lt (st+1) (by omega : 0 < 2)
 have n1:=kidNd h1 h2 _ m1
 have n2:=kidNd h1 h2 _ m2
 have x1 : (2*i+st % 2) ^^^ 1=2*i+(st+1) % 2:=by
   have a1 : ((2*i+st % 2) ^^^ 1) / 2=(2*i+st % 2) / 2:=by rw [Nat.xor_div_two];simp
   have a2 : ((2*i+st % 2) ^^^ 1) % 2=((2*i+st % 2)+1) % 2:=Nat.xor_mod_two_eq
   omega
 have p1:=Nat.two_pow_pos (T.bt (2*i+st % 2))
 have p2:=Nat.two_pow_pos (T.bt (2*i+(st+1) % 2))
 have q1:=(h.cap _ n1).2.1
 have q2:=(h.cap _ n2).2.1
 have S : ∀ a,Own T (2*i+st % 2) a→Own T (2*i+(st+1) % 2) a→False:=fun a k1 k2 => by
   have:=h.sep _ _ a (by omega) n1.2 (by omega) n2.2 k1 k2
   omega
 refine ⟨n1,n2, ?_,by rw [← x1];exact (h.bt _ n1).2.1, ?_,apart (fun a a1 a2 a3 a4 => S a (Or.inr ⟨n1,Or.inl ⟨a1,a2⟩⟩) (Or.inr ⟨n2,Or.inl ⟨a3,a4⟩⟩)) (by omega) (by omega),
   apart (fun a a1 a2 a3 a4 => S a (Or.inr ⟨n1,Or.inr (Or.inl ⟨a1,a2⟩)⟩) (Or.inr ⟨n2,Or.inr (Or.inl ⟨a3,a4⟩)⟩)) (by omega) (by omega)⟩
 · rw [log2_half n1.1,log2_half n2.1];congr 2;omega
 · rw [← x1,BitVec.ofNat_xor]
open ShrincsGolfCandidate.S2769.Scheme
theorem pairsP_cons_mod (m : Nat) (l r : PSt) (x : Nat) (L R : List Nat) :
  pairsP m l r (x :: L) R =
   (inResidue m r.es R ((l.at' x).toNat % m)).map (fun y => (x,y)) ++ pairsP m l r L R:=by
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
def clearCode : List (BitVec 32):=[0x00033023#32,0x00830313#32,0xfe731ce3#32]
shrincs_block clearBlock:=symRun {} clearCode 0x1000#64 3
theorem qLu (hc : HJ im pc clearCode) (s : F7) (hp : s.pc=pc)
   (a z : Nat) (ha : a % 8=0) (hz : z≤JG) (hl : a+8≤z)
   (start : s.getReg .x6=ED a) (stop : s.getReg .x7=ED z) :
   ∃ t,Steps im s 3 3 t∧t.pc=(if a+8=z then pc+12 else pc) ∧
     t.getReg .x6=ED (a+8)∧GB [.x6] s t ∧
     t.getMem (ED a)=0 ∧
     ∀ p,p≠ED a→t.getMem p=s.getMem p:=by
 have hm : JG=2^24:=rfl
 have hv : accessValid (s.getReg .x6) 8=true:=by
   rw [start]
   apply accessValid_of_nat <;> rw [HM (by omega)] <;> omega
 have e : s.getReg .x6+8#64=BitVec.ofNat 64 (a+8):=by rw [start];exact IU _ 8
 refine ⟨_,symRun_reloc clearBlock (by decide) hc s hp ?_,?_,e,HX rfl s _,?_,?_⟩
 · simpa only [Result.obligs,clearBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,IT] using hv
 · simp only [SymState.toState_pc,clearBlock.res,E.eval,BinOp.eval,CmpOp.eval,e,stop]
   have iff : ED (a+8)=ED z↔a+8=z:=by
     rw [← BitVec.toNat_inj,HM (by omega),HM (by omega)]
   simp only [bne_iff_ne,ne_eq,iff]
   by_cases h : a+8=z
   · rw [if_neg (by simp [h]),if_pos h];exact bv_reloc_pc0 pc 12
   · rw [if_pos h,if_neg h];simp
 · simp [SymState.toState_getMem,clearBlock.res,memEval,Addr.eval,E.eval,start]
 · intro p h
   rw [SymState.toState_getMem,memEval_eq_of_ne]
   intro kv he
   simp only [clearBlock.res,List.mem_singleton] at he
   subst kv
   simpa only [Addr.eval,E.eval,start,IT] using h
def indexCode : List (BitVec 32):=[
 0x0044e303#32,0x0304b383#32,0x0266f6b3#32,0x02677733#32,0x02770733#32,
 0x00d70733#32,0x02677733#32,0x00c4e303#32,0x00371713#32,0x00e30333#32,
 0x00289393#32,0x00730e33#32,0x0043c393#32,0x00730333#32]
shrincs_block indexBlock:=symRun {} indexCode 0x1000#64 14
theorem clear_run (hc : HJ im pc clearCode) (n : Nat) (hn : 0 < n)
    (a z : Nat) (ha : a % 8=0) (hz : z≤JG) (len : a+8*n=z)
    (s : F7) (hp : s.pc=pc)
    (start : s.getReg .x6=ED a) (stop : s.getReg .x7=ED z) :
    ∃ t,Steps im s (3*n) (3*n) t∧t.pc=pc+12 ∧
      t.getReg .x6=ED z∧GB [.x6] s t ∧
      (∀ i < n,t.getMem (ED (a+8*i))=0) ∧
      MemEqOutside [(a,z)] s t:=by
  induction n generalizing a s with
  | zero => omega
  | succ n ih =>
    have hm : JG=2^24:=rfl
    obtain ⟨u,run,pu,ru,gu,zero,mem⟩:=qLu hc s hp a z ha hz (by omega) start stop
    have away : ∀ p : Word,p.toNat < a∨z≤p.toNat→u.getMem p=s.getMem p:=by
      intro p h
      apply mem
      rintro rfl
      rw [HM (by omega)] at h
      omega
    by_cases h : n=0
    · subst n
      have e : a+8=z:=by omega
      rw [if_pos e] at pu
      refine ⟨u,run,pu,by rw [ru,e],gu, ?_,fun p h => away p (h _ (List.mem_cons_self ..))⟩
      intro i hi
      obtain rfl : i=0:=by omega
      exact zero
    rw [if_neg (by omega)] at pu
    obtain ⟨v,r,p,g,keep,cl,out⟩:=ih (by omega) (a+8) (by omega) (by omega) u pu ru
      ((gu _ (by decide)).trans stop)
    rw [show 3*(n+1)=3+3*n by omega]
    refine ⟨v,run.trans r,p,g,gu.trans keep (by decide) (by decide),?_,?_⟩
    · rintro (_|i) hi
      · rw [out]
        · exact zero
        simp only [List.mem_singleton,forall_eq,Nat.mul_zero,Nat.add_zero]
        rw [HM (by omega)]
        omega
      · rw [show a+8*(i+1)=a+8+8*i by omega]
        exact cl i (by omega)
    · intro p h
      have he : p.toNat < a∨z≤p.toNat:=h _ (List.mem_cons_self ..)
      rw [out,away _ he]
      simp only [List.mem_singleton,forall_eq]
      omega
structure RowAt (s : F7) (a m b : Nat) : Prop where
 align : a % 8=0
 bound : a+64≤0x60000
 modulus : (extractWord32 (s.getMem (ED a)) 1).toNat=m
 buckets : (extractWord32 (s.getMem (ED (a+8))) 1).toNat=b
 radix : (s.getMem (ED (a+48))).toNat=2^64 % m
def slot (b x side : Nat):=b+8*x+4*side
theorem index_run (hc : HJ im pc indexCode) (s : F7) (hp : s.pc=pc)
   (a m b side : Nat) (hm : 0 < m) (hu : m≤2^20) (hs : side < 2)
   (row : RowAt s a m b) (base : s.getReg .x9=ED a)
   (par : s.getReg .x17=ED side)
   (v : Node) (hv : InMerkle v∨m=1)
   (lo : s.getReg .x13=nodeLo0 v) (hi : s.getReg .x14=nodeLo1 v) :
   ∃ t,Steps im s 14 26 t∧t.pc=pc+56 ∧
     t.getReg .x6=ED (slot b (v.toNat % m) (1-side)) ∧
     t.getReg .x28=ED (slot b (v.toNat % m) side) ∧
     GB [.x6,.x7,.x13,.x14,.x28] s t ∧ ∀ p,t.getMem p=s.getMem p:=by
 have ha:=row.align
 have hb:=row.bound
 have hm' : JG=2^24:=rfl
 let d:=(extractWord32 (s.getMem (s.getReg .x9)) 1).zeroExtend 64
 let k:=s.getMem (s.getReg .x9+48#64)
 have hd : d.toNat=m:=by
   simp [d,base,row.modulus];omega
 have hk : k.toNat=2^64 % m:=by
   unfold k
   rw [base,IU a 48,row.radix]
 have bb : (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 =
     ED b:=by
   rw [base,IU a 8,← row.buckets]
   apply IS
   simp
 have red : rv64_remu (rv64_remu (s.getReg .x14) d*k+rv64_remu (s.getReg .x13) d) d =
     ED (v.toNat % m):=by
   rw [lo,hi]
   apply IS
   rw [HM (by have:=Nat.mod_lt v.toNat hm;omega)]
   exact (residue_eq v d k (by omega) (by omega) (by rw [hd];exact hk) (by rw [hd];exact hv)).trans (by rw [hd])
 have offset : ED b+(ED (v.toNat % m) <<< 3) =
     ED (b+8*(v.toNat % m)):=by
   apply IS
   simp only [BitVec.toNat_shiftLeft,BitVec.toNat_add,IZ,Nat.shiftLeft_eq]
   omega
 refine ⟨_,symRun_reloc indexBlock (by decide) hc s hp ?_,bv_reloc_pc0 pc 56,?_,?_,
   HX rfl s _,fun _ => rfl⟩
 · simp only [Result.obligs,indexBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
   simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
     IZ]
   omega
 · change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 +
     (rv64_remu (rv64_remu (s.getReg .x14) d*k+rv64_remu (s.getReg .x13) d) d <<< 3) +
     ((s.getReg .x17 <<< 2) ^^^ 4#64)=_
   rw [bb,red,offset,par]
   interval_cases side
   · exact IU _ 4
   · exact IU _ 0
 · change (extractWord32 (s.getMem (s.getReg .x9+8#64)) 1).zeroExtend 64 +
     (rv64_remu (rv64_remu (s.getReg .x14) d*k+rv64_remu (s.getReg .x13) d) d <<< 3) +
     (s.getReg .x17 <<< 2)=_
   rw [bb,red,offset,par]
   interval_cases side <;> exact IU _ _
def Queue (s : F7) (p eb : Nat) (xs : List Nat) : Prop :=
 (s.getHalfword (ED p)).toNat=hd1 xs ∧
 (s.getHalfword (ED (p+2))).toNat=hd1 xs.reverse ∧
 Chain 32 s eb xs
def Queues (s : F7) (b m side eb : Nat) (es : List PEnt) (n : Nat) : Prop :=
 ∀ x < m,Queue s (slot b x side) eb (inResidue m es (List.range n) x)
theorem clear_queues {s : F7} {a n b m : Nat} (lo : a≤b) (hi : b+8*m≤a+8*n)
   (ha : a % 8=0) (hb : b % 8=0) (hz : a+8*n≤JG)
   (cl : ∀ i < n,s.getMem (ED (a+8*i))=0)
   (side eb : Nat) (hs : side < 2) (es : List PEnt) :
   Queues s b m side eb es 0:=by
 intro x hx
 have hm : JG=2^24:=rfl
 have h : ∀ off < 4,s.getHalfword (ED (slot b x side+off))=0:=by
   intro off hf
   have e : alignToDword (ED (slot b x side+off)) =
     ED (a+8*((b-a)/8+x)):=by
    apply IS
    unfold slot
    rw [alignToDword_toNat,HM (by omega),HM (by omega)]
    omega
   rw [MachineState.getHalfword,e,cl _ (by omega)]
   simp [extractHalfword]
 refine ⟨?_,?_,trivial⟩
 · exact congrArg BitVec.toNat (h 0 (by decide))
 · rw [h 2 (by decide)];rfl
def headCode : List (BitVec 32):=[0x00035383#32]
theorem head_run (hc : HJ im pc headCode) (s : F7) (hp : s.pc=pc)
   (p : Nat) (reg : s.getReg .x6=ED p) (ha : p % 2=0)
   (hz : p+2≤JG) :
   ∃ t,Steps im s 1 1 t∧t.pc=pc+4 ∧
    (t.getReg .x7).toNat=(s.getHalfword (ED p)).toNat ∧
    GB [.x7] s t ∧ ∀ q,t.getMem q=s.getMem q:=by
 have hf : fetch im s=some (.base (.LHU .x7 .x6 0)) :=
   (CodeAt.fetch_at hc 0 0x00035383#32 rfl s (by simpa using hp)).trans rfl
 have hm : JG=2^24:=rfl
 have acc : accessValid (s.getReg .x6) 2=true:=by
   rw [reg]
   apply accessValid_of_nat <;> rw [HM (by omega)] <;> omega
 have step : ordinaryStep s (.base (.LHU .x7 .x6 0)) =
    some ((s.setReg .x7 ((s.getHalfword (s.getReg .x6)).zeroExtend 64)).setPC (s.pc+4)):=by
   simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,show signExtend12 0#12=0#64 from rfl,acc]
 refine ⟨_,Steps.step hf step (Steps.refl _),congrArg (· + 4) hp,?_,?_,fun _ => rfl⟩
 · change ((s.getHalfword (s.getReg .x6)).zeroExtend 64).toNat=_
   rw [reg]
   simp;omega
 · intro r hr
   exact MachineState.getReg_setReg_ne s .x7 r _ (fun h => hr (by simp [h]))
def stateCode : List (BitVec 32):=[0x0274a023#32,0x0018c893#32,0x0114ae23#32]
shrincs_block stateBlock:=symRun {noAlias:=true} stateCode 0x1000#64 3
private theorem halves (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 0=v ∧
    extractWord32 (replaceWord32 w 1 v) 1=v ∧
    extractWord32 (replaceWord32 w 1 v) 0=extractWord32 w 0:=by
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp [extractWord32,replaceWord32,hi,
      show 32+i < 64 by omega,show i < 64 by omega]
  · rw [show 4294967295#64=(BitVec.allOnes 32).zeroExtend 64 by rfl]
    rw [BitVec.zeroExtend,BitVec.getElem_setWidth]
    simp
  · rw [show 4294967295#32=BitVec.allOnes 32 by rfl]
    simp only [BitVec.getElem_allOnes,implies_true]
theorem state_run (hc : HJ im pc stateCode) (s : F7) (hp : s.pc=pc)
   (a side : Nat) (ha : a % 8=0) (hb : a+64≤0x60000) (hs : side < 2)
   (base : s.getReg .x9=ED a) (par : s.getReg .x17=ED side)
   (small : (s.getReg .x7).toNat < 2^16) :
   ∃ t,Steps im s 3 3 t∧t.pc=pc+12 ∧
    (extractWord32 (t.getMem (ED (a+32))) 0).toNat=(s.getReg .x7).toNat ∧
    (extractWord32 (t.getMem (ED (a+24))) 1).toNat=1-side ∧
    extractWord32 (t.getMem (ED (a+24))) 0 =
     extractWord32 (s.getMem (ED (a+24))) 0 ∧
    GB [.x17] s t∧MemEqOutside [(a+24,a+40)] s t:=by
 have hm : JG=2^24:=rfl
 have step:=symRun_reloc stateBlock (by decide) hc s hp (by
   simp only [Result.obligs,stateBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
   simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
    IZ]
   omega)
 let t:=stateBlock.res.st.toState s (stateBlock.res.pc.eval s+(pc - 4096#64))
 have mem (q : Word) : t.getMem q =
    if q=ED (a+24) then
     replaceWord32 (s.getMem (ED (a+24))) 1 (EK (1-side))
    else if q=ED (a+32) then
     replaceWord32 (s.getMem (ED (a+32))) 0 ((s.getReg .x7).truncate 32)
    else s.getMem q:=by
   simp only [t,SymState.toState_getMem,stateBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
    StoreKind.merge,base,par,IU a 24,IU a 32]
   interval_cases side <;> rfl
 refine ⟨t,step,bv_reloc_pc0 pc 12,?_,?_,?_,HX rfl s _,?_⟩
 · have ne : ED (a+32)≠ED (a+24):=by
    rw [ne_eq,← BitVec.toNat_inj,HM (by omega),HM (by omega)]
    omega
   rw [mem,if_neg ne,if_pos rfl,(halves _ _).1]
   simp;omega
 · rw [mem,if_pos rfl,(halves _ _).2.1,IZ];omega
 · rw [mem,if_pos rfl,(halves _ _).2.2]
 · intro p h
   have hh : p.toNat < a+24∨a+40≤p.toNat:=h _ (List.mem_cons_self ..)
   rw [mem,if_neg,if_neg] <;> rintro rfl <;> rw [HM (by omega)] at hh <;> omega
def qLl:=indexCode ++ headCode ++ stateCode
theorem read_prefix (hc : HJ im pc qLl) (s : F7) (hp : s.pc=pc)
  (a m b eb : Nat) (hm : 0 < m) (hu : m≤2^20)
  (ba : b % 8=0) (hiB : b+8*m≤JG)
  (loE : 0x700000≤eb) (bound : eb+24*65536≤2^64)
  (row : RowAt s a m b) (base : s.getReg .x9=ED a)
  (X Y : List PEnt) (st nl nr : Nat)
  (hl : nl≤X.length) (hr : nr≤Y.length)
  (he : st / 2 < if st % 2=0 then nl else nr)
  (par : s.getReg .x17=ED (st%2))
  (small : st / 2 < 65535)
  (queues : Queues s b m (1-st%2) eb (if st % 2=0 then Y else X)
   (if st % 2=0 then min (st/2) nr else min (st/2+1) nl)) :
  let v:=((if st % 2=0 then X else Y).getD (st / 2) default).v
  InMerkle v∨m=1→s.getReg .x13=nodeLo0 v→s.getReg .x14=nodeLo1 v →
  ∃ t,Steps im s 18 30 t∧t.pc=pc+72 ∧
   t.getReg .x28=ED (slot b (v.toNat % m) (st%2)) ∧
   (extractWord32 (t.getMem (ED (a+24))) 1).toNat=(st+1)%2 ∧
   extractWord32 (t.getMem (ED (a+24))) 0 =
    extractWord32 (s.getMem (ED (a+24))) 0 ∧
   GB [.x6,.x7,.x13,.x14,.x17,.x28] s t∧MemEqOutside [(a+24,a+40)] s t ∧
   ∃ xs,(extractWord32 (t.getMem (ED (a+32))) 0).toNat=hd1 xs ∧
    Chain 32 t eb xs∧newP m (X.take nl) (Y.take nr) st=xs.map
     (fun k => if st%2=0 then (st/2,k) else (k,st/2)):=by
 intro v hv lo hi
 have ci : HJ im pc indexCode:=by
  have h:=CodeAt.sub hc 0 14 (by decide)
  rwa [show pc+ED (4*0)=pc from IT pc] at h
 have ch : HJ im (pc+56) headCode:=CodeAt.sub hc 14 1 (by decide)
 have cs : HJ im (pc+60) stateCode:=CodeAt.sub hc 15 3 (by decide)
 obtain ⟨u,ru,pu,opp,own,gu,mu⟩:=index_run ci s hp a m b (st%2) hm hu
  (by omega) row base par v hv lo hi
 have lt:=Nat.mod_lt v.toNat hm
 obtain ⟨w,rw',pw,head,gw,mw⟩:=head_run ch u pu _ opp (by unfold slot;omega)
  (by unfold slot;omega)
 have eq : ∀ p,w.getMem p=s.getMem p:=fun p => (mw p).trans (mu p)
 have h16 : (w.getReg .x7).toNat < 2^16:=by rw [head];exact BitVec.isLt _
 rw [MachineState.getHalfword,mu] at head
 have hg:=gu.trans gw (fun _ h => h) (by decide)
 rw [BitVec.add_assoc] at pw
 obtain ⟨t,rt,pt,first,next,cnt,gt,mt⟩:=state_run cs w pw a (st%2) row.align row.bound
  (by omega) ((hg _ (by decide)).trans base) ((hg _ (by decide)).trans par) h16
 refine ⟨t,(ru.trans rw').trans rt,by rw [pt,BitVec.add_assoc];rfl,
  (gt _ (by decide)).trans ((gw _ (by decide)).trans own),by omega,
  by rw [cnt,eq],hg.trans gt (by decide) (by decide),fun p h => (mt p h).trans (eq p),?_⟩
 have hq:=queues _ lt
 refine ⟨_,first.trans (head.trans hq.1),Chain.congr ?_ hq.2.2,newP_read_mod hl hr he⟩
 intro i hi
 have il:=List.mem_range.mp (List.mem_filter.mp hi).1
 split at il <;> have : i < 65536:=by omega
 all_goals
  unfold fld lw
  rw [mt,eq]
  simp only [List.mem_singleton,forall_eq]
  have:=row.bound
  rw [HM (by omega)]
  omega
theorem read_run (hc : HJ im pc qLl) (s : F7) (hp : s.pc=pc)
  (a m b eb : Nat) (hm : 0 < m) (hu : m≤2^20)
  (ba : b % 8=0) (hiB : b+8*m≤JG)
  (loE : 0x700000≤eb) (bound : eb+24*65536≤2^64)
  (row : RowAt s a m b) (base : s.getReg .x9=ED a)
  (X Y : List PEnt) (st : Nat) (he : st / 2 < (if st % 2=0 then X else Y).length)
  (par : s.getReg .x17=ED (st%2))
  (small : st / 2 < 65535)
  (queues : Queues s b m (1-st%2) eb (if st % 2=0 then Y else X)
   (if st % 2=0 then min (st/2) Y.length else min (st/2+1) X.length)) :
  let v:=((if st % 2=0 then X else Y).getD (st / 2) default).v
  InMerkle v∨m=1→s.getReg .x13=nodeLo0 v→s.getReg .x14=nodeLo1 v →
  ∃ t,Steps im s 18 30 t∧t.pc=pc+72 ∧
   t.getReg .x28=ED (slot b (v.toNat % m) (st%2)) ∧
   (extractWord32 (t.getMem (ED (a+24))) 1).toNat=(st+1)%2 ∧
   extractWord32 (t.getMem (ED (a+24))) 0 =
    extractWord32 (s.getMem (ED (a+24))) 0 ∧
   GB [.x6,.x7,.x13,.x14,.x17,.x28] s t∧MemEqOutside [(a+24,a+40)] s t ∧
   ∃ xs,(extractWord32 (t.getMem (ED (a+32))) 0).toNat=hd1 xs ∧
    Chain 32 t eb xs∧newP m X Y st=xs.map
     (fun k => if st%2=0 then (st/2,k) else (k,st/2)):=by
 have hl : st / 2 < if st % 2=0 then X.length else Y.length:=by
  split <;> rename_i h <;> simpa [h] using he
 simpa only [List.take_length] using read_prefix hc s hp a m b eb hm hu ba hiB loE bound row
  base X Y st X.length Y.length le_rfl le_rfl hl par small queues
structure Publish (s t : F7) (p eb j : Nat) : Prop where
 head : (t.getHalfword (ED p)).toNat =
  let h:=(s.getHalfword (ED p)).toNat
  if h=0 then j+1 else h
 tail : (t.getHalfword (ED (p+2))).toNat=j+1
 other : ∀ a,a % 2=0→a < JG→eb+24*(j+1)≤a→a+2≤p∨p+4≤a →
  t.getHalfword (ED a)=s.getHalfword (ED a)
 link : ∀ k≤j,fld 32 t eb k =
  if (s.getHalfword (ED (p+2))).toNat=k+1 then j+1 else fld 32 s eb k
private theorem tail_eq (xs : List Nat) (k : Nat) :
  hd1 xs.reverse=k+1↔xs.getLast? = some k:=by
 rw [← List.head?_reverse]
 cases xs.reverse <;> simp [hd1]
theorem qLm {s t : F7} {b m side eb j : Nat} {es : List PEnt}
   (ba : b % 8=0) (bs : side < 2) (be : eb+24*(j+1)≤b) (bz : b+8*m≤JG)
   (hm : 0 < m) (q : Queues s b m side eb es j)
   (fresh : fld 32 s eb j=0)
   (write : Publish s t (slot b ((es.getD j default).v.toNat % m) side) eb j) :
   Queues t b m side eb es (j+1):=by
 generalize hx : (es.getD j default).v.toNat % m=x at write
 have lt : x < m:=hx ▸ Nat.mod_lt _ hm
 let xs:=inResidue m es (List.range j) x
 have link (k : Nat) (hk : k≤j) :
     fld 32 t eb k=if xs.getLast? = some k then j+1 else fld 32 s eb k:=by
   simp only [write.link k hk,(q x lt).2.1,tail_eq,xs]
 intro y hy
 rw [List.range_succ,inResidue,List.filter_append,List.filter_cons,List.filter_nil,hx]
 by_cases eq : x=y
 · subst y
   rw [if_pos (by simp)]
   have end0 : fld 32 t eb j=0:=by
     rw [link j le_rfl,if_neg,fresh]
     intro h
     exact Nat.lt_irrefl j (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? h)).1)
   refine ⟨?_,?_,chain_snoc (List.nodup_range.filter _) (q x lt).2.2 end0
     (fun k hk => link k (List.mem_range.mp (List.mem_filter.mp hk).1).le)⟩
   · change _=hd1 (xs ++ [j])
     rw [write.head]
     have h : (s.getHalfword (ED (slot b x side))).toNat=hd1 xs:=(q x lt).1
     simp only [h]
     cases xs <;> simp [hd1]
   · rw [List.reverse_append]
     exact write.tail
 · rw [if_neg (by simpa using eq),List.append_nil]
   have h:=q y hy
   refine ⟨?_, ?_,Chain.congr ?_ h.2.2⟩
   · rw [write.other _ (by unfold slot;omega) (by unfold slot;omega) (by unfold slot;omega) (by unfold slot;omega)]
     exact h.1
   · rw [write.other _ (by unfold slot;omega) (by unfold slot;omega) (by unfold slot;omega) (by unfold slot;omega)]
     exact h.2.1
   · intro k hk
     rw [link k (List.mem_range.mp (List.mem_filter.mp hk).1).le,if_neg]
     intro e
     exact eq ((beq_iff_eq.mp (List.mem_filter.mp (List.mem_of_getLast? e)).2).symm.trans
      (beq_iff_eq.mp (List.mem_filter.mp hk).2))
private theorem keepHigh (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 1=extractWord32 w 1:=by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractWord32,replaceWord32,hi,show 32+i < 64 by omega,show i < 64 by omega,
    BitVec.zeroExtend,BitVec.getElem_setWidth]
  rw [show 18446744069414584320#64 = ~~~((BitVec.allOnes 32).zeroExtend 64) from rfl]
  rw [BitVec.getElem_not,BitVec.zeroExtend,BitVec.getElem_setWidth]
  simp
private theorem half32 (w : Word) (d : Nat) (hd : d < 8) :
  (extractHalfword w (d/2)).toNat =
  (extractWord32 w (d/4)).toNat / 2^(16*(d%4/2)) % 65536:=by
 interval_cases d <;>
  simp [extractHalfword,extractWord32,BitVec.toNat_ushiftRight] <;> omega
def Store (s t : F7) (p v : Nat) : Prop :=
 (∀ a,a % 2=0→a < JG →
  (t.getHalfword (ED a)).toNat =
   if a=p then v % 65536 else if a=p+2 then v / 65536 % 65536
   else (s.getHalfword (ED a)).toNat) ∧
 ∀ q : Word,q.toNat < p - p%8∨p - p%8+8≤q.toNat→t.getMem q=s.getMem q
private theorem qLr (s : F7) (p v : Nat)
   (ha : p % 4=0) (hz : p+4≤JG) :
   Store s (s.setWord32 (ED p) (EK v)) p v:=by
 have hm : JG=2^24:=rfl
 have pt:=HM (show p < 2^64 by omega)
 constructor
 · intro a ae az
   have at':=HM (show a < 2^64 by omega)
   simp only [MachineState.getHalfword,MachineState.setWord32,byteOffset_eq,pt,at']
   by_cases h : alignToDword (ED a)=alignToDword (ED p)
   · have e:=congrArg BitVec.toNat h
     rw [alignToDword_toNat,alignToDword_toNat,pt,at'] at e
     rw [h,MachineState.getMem_setMem_eq,half32 _ _ (by omega),half32 _ _ (by omega)]
     generalize s.getMem _=w
     have hh : (p%8/4=0∨p%8/4=1):=by omega
     have ha' : a%8/4=0∨a%8/4=1:=by omega
     rcases hh with h0 | h0 <;> rcases ha' with h1 | h1 <;> rw [h0,h1]
     · rw [(halves _ _).1,IZ]
       have : a%8%4/2=0∨a%8%4/2=1:=by omega
       rcases this with h2 | h2 <;> rw [h2] <;> split_ifs <;> omega
     · rw [keepHigh,if_neg (by omega),if_neg (by omega)]
     · rw [(halves _ _).2.2,if_neg (by omega),if_neg (by omega)]
     · rw [(halves _ _).2.1,IZ]
       have : a%8%4/2=0∨a%8%4/2=1:=by omega
       rcases this with h2 | h2 <;> rw [h2] <;> split_ifs <;> omega
   · rw [MachineState.getMem_setMem_ne h]
     rw [← BitVec.toNat_inj,alignToDword_toNat,alignToDword_toNat,pt,at'] at h
     rw [if_neg (by omega),if_neg (by omega)]
 · intro q h
   apply MachineState.getMem_setMem_ne
   rw [ne_eq,← BitVec.toNat_inj,alignToDword_toNat,pt]
   omega
def publishCode : List (BitVec 32):=[
 0x002e5303#32,0x02030063#32,0x00131e93#32,0x006e8eb3#32,0x003e9e93#32,
 0x01d803b3#32,0xfe838393#32,0x00f3aa23#32,0x000e5303#32,
 0x01079393#32,0x0063e3b3#32,0x00031463#32,0x00f3e3b3#32,0x007e2023#32]
shrincs_block tailPtr:=symRun {} ((publishCode.drop 2).take 5) 0x1000#64 5
shrincs_block packSlot:=symRun {} ((publishCode.drop 9).take 3) 0x1000#64 3
shrincs_block setHead:=symRun {} ((publishCode.drop 12).take 1) 0x1000#64 1
theorem loadHalf {off : BitVec 12} (s : F7)
   (hf : fetch im s=some (.base (.LHU .x6 .x28 off)))
   {a : Nat} (addr : s.getReg .x28+signExtend12 off=ED a)
   (ha : a%2=0) (hz : a+2≤JG) :
   ∃ t,Steps im s 1 1 t∧t.pc=s.pc+4 ∧
    t.getReg .x6=ED (s.getHalfword (ED a)).toNat ∧
    GB [.x6] s t ∧ ∀ q,t.getMem q=s.getMem q:=by
 have hm : JG=2^24:=rfl
 have acc : accessValid (ED a) 2=true:=by
   apply accessValid_of_nat <;> rw [HM (by omega)] <;> omega
 have step : ordinaryStep s (.base (.LHU .x6 .x28 off)) =
    some ((s.setReg .x6 ((s.getHalfword (ED a)).zeroExtend 64)).setPC (s.pc+4)):=by
   simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc]
 refine ⟨_,Steps.step hf step (Steps.refl _),rfl,?_,?_,fun _ => rfl⟩
 · change (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64=_
   apply IS
   simp
 · intro r hr
   exact MachineState.getReg_setReg_ne s .x6 r _ (fun h => hr (by simp [h]))
private theorem qLo {off : BitVec 12} {r d : Reg} (s : F7)
  (hf : fetch im s=some (.base (.SW r d off)))
  {p v : Nat} (addr : s.getReg r+signExtend12 off=ED p)
  (val : s.getReg d=ED v) (ha : p%4=0) (hz : p+4≤JG) :
  ∃ t,Steps im s 1 1 t∧t.pc=s.pc+4 ∧
   (∀ r,t.getReg r=s.getReg r)∧Store s t p v:=by
 have hm : JG=2^24:=rfl
 have acc : accessValid (ED p) 4=true:=by
  apply accessValid_of_nat <;> rw [HM (by omega)] <;> omega
 have step : ordinaryStep s (.base (.SW r d off)) =
   some ((s.setWord32 (ED p) (EK v)).setPC (s.pc+4)):=by
  have e : (ED v).truncate 32=EK v:=by
   apply IS
   simp
  simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc,val,e]
 exact ⟨_,Steps.step hf step (Steps.refl _),rfl,fun _ => rfl,qLr s p v ha hz⟩
private theorem qLw (hc : HJ im pc publishCode) (s : F7)
  (hp : s.pc=pc+8) (eb k : Nat) (base : s.getReg .x16=ED eb)
  (tail : s.getReg .x6=ED (k+1)) :
  ∃ t,Steps im s 5 5 t∧t.pc=pc+28∧t.getReg .x7=ED (eb+24*k) ∧
   GB [.x7,.x29] s t ∧ ∀ q,t.getMem q=s.getMem q:=by
 refine ⟨_,symRun_reloc tailPtr rfl (CodeAt.sub hc 2 5 (by decide)) s hp trivial,
  (bv_reloc_pc0 _ 20).trans (BitVec.add_assoc ..),?_,HX rfl s _,fun _ => rfl⟩
 change s.getReg .x16+(((s.getReg .x6 <<< 1)+s.getReg .x6) <<< 3)+18446744073709551592#64=_
 rw [tail,base,t24,IU]
 rw [show eb+24*(k+1)=eb+24*k+24 by omega,← IU,BitVec.add_assoc]
 exact IT _
private theorem combine (j h : Nat) (hj : j < 65536) (hh : h < 65536) :
  (ED j <<< 16 ||| ED h)=ED (65536*j+h):=by
 apply IS
 rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
  HM (by omega),HM (by omega),
  HM (by omega),Nat.mod_eq_of_lt (by omega),Nat.mul_comm,
  ← Nat.two_pow_add_eq_or_of_lt (by omega : h < 2^16)]
private theorem slot_pack (hc : HJ im pc publishCode) (s : F7)
   (hp : s.pc=pc+36) (j h : Nat) (hj : j < 65536) (hh : h < 65536)
   (idx : s.getReg .x15=ED j) (head : s.getReg .x6=ED h) :
   ∃ t,Steps im s (if h=0 then 4 else 3) (if h=0 then 4 else 3) t ∧
     t.pc=pc+52∧t.getReg .x7=ED (65536*j+if h=0 then j else h) ∧
     GB [.x7] s t ∧ ∀ q,t.getMem q=s.getMem q:=by
 have step:=symRun_reloc packSlot rfl (CodeAt.sub hc 9 3 (by decide)) s hp trivial
 let u:=packSlot.res.st.toState s (packSlot.res.pc.eval s+(pc+36-4096#64))
 have g : GB [.x7] s u:=HX rfl s _
 have mem : ∀ q,u.getMem q=s.getMem q:=fun _ => rfl
 have x7 : u.getReg .x7=ED (65536*j+h):=by
   change (s.getReg .x15 <<< 16 ||| s.getReg .x6)=_
   rw [idx,head,combine j h hj hh]
 have next : u.pc=if h=0 then pc+48 else pc+52:=by
   simp only [u,SymState.toState_pc,packSlot.res,E.eval,CmpOp.eval,head,bne_iff_ne,ne_eq]
   have eq : ED h=0#64↔h=0:=by
     rw [← BitVec.toNat_inj,HM (by omega)];rfl
   by_cases h0 : h=0
   · rw [if_neg (by simp [h0]),if_pos h0]
     exact (bv_reloc_pc0 _ 12).trans (BitVec.add_assoc ..)
   · rw [if_pos (mt eq.mp h0),if_neg h0]
     exact (bv_reloc_pc0 _ 16).trans (BitVec.add_assoc ..)
 by_cases h0 : h=0
 · subst h
   rw [if_pos rfl] at next
   have st:=symRun_reloc setHead rfl (CodeAt.sub hc 12 1 (by decide)) u next trivial
   refine ⟨_,step.trans st,(bv_reloc_pc0 _ 4).trans (BitVec.add_assoc ..),?_,
     g.trans (SymState.regsPreserved (clob :=[.x7]) rfl u _) (by decide) (by decide),mem⟩
   change (u.getReg .x7 ||| u.getReg .x15)=BitVec.ofNat 64 (65536*j+j)
   rw [x7,g _ (by decide),idx,← combine j 0 hj (by decide)]
   simpa using combine j j hj hj
 · simp only [if_neg h0] at next ⊢
   exact ⟨u,step,next,x7,g,mem⟩
private theorem Store.frame {s t u w : F7} {p v : Nat}
   (st : Store u w p v) (mu : ∀ q,u.getMem q=s.getMem q)
   (mw : ∀ q,t.getMem q=w.getMem q) : Store s t p v:=by
 constructor
 · intro a ha hz
   have e:=st.1 a ha hz
   simp only [MachineState.getHalfword,mu,mw] at e ⊢
   exact e
 · intro q h
   rw [mw,st.2 q h,mu]
private def qLk (eb k : Nat):=eb+24*(k-1)+20
private theorem qLx (hc : HJ im pc publishCode) (s : F7)
    (hp : s.pc=pc) (p eb j h k : Nat)
    (pa : p % 4=0) (ea : eb % 8=0) (sep : eb+24*(j+1)≤p) (hz : p+4≤JG)
    (ptr : s.getReg .x28=ED p) (base : s.getReg .x16=ED eb)
    (idx : s.getReg .x15=ED (j+1))
    (head : (s.getHalfword (ED p)).toNat=h)
    (tail : (s.getHalfword (ED (p+2))).toNat=k)
    (hk : k≤j) (empty : k=0↔h=0) :
    ∃ t,Steps im s (if k=0 then 2 else 9) (if k=0 then 2 else 9) t ∧
      t.pc=pc+36∧t.getReg .x6=ED h∧GB [.x6,.x7,.x29] s t ∧
      (if k=0 then ∀ q,t.getMem q=s.getMem q else Store s t (qLk eb k) (j+1)):=by
  have hm : JG=2^24:=rfl
  have hf : fetch im s=some (.base (.LHU .x6 .x28 2)) :=
    (CodeAt.fetch_at hc 0 0x002e5303#32 rfl s (by simpa using hp)).trans rfl
  obtain ⟨u,run,pu,ru,gu,mu⟩:=loadHalf s hf (a:=p+2)
    (by rw [ptr];exact IU _ 2) (by omega) (by omega)
  rw [tail] at ru
  rw [hp] at pu
  have hf' : fetch im u=some (.base (.BEQ .x6 .x0 32)) :=
    (CodeAt.fetch_at hc 1 0x02030063#32 rfl u pu).trans rfl
  let w:=u.setPC (if k=0 then pc+36 else pc+8)
  have br : Steps im u 1 1 w:=by
    have eq : ED k=0#64↔k=0:=by
      rw [← BitVec.toNat_inj,HM (by omega)];rfl
    refine Steps.step hf' ?_ (Steps.refl _)
    change some (if (u.getReg .x6 == 0#64)=true then u.setPC (u.pc+32) else u.setPC (u.pc+4))=some w
    simp only [ru,beq_iff_eq,eq,pu,w,BitVec.add_assoc]
    split <;> rfl
  have gw : GB [.x6] s w:=gu
  have mw : ∀ q,w.getMem q=s.getMem q:=mu
  have pw : w.pc=if k=0 then pc+36 else pc+8:=rfl
  by_cases hk0 : k=0
  · simp only [if_pos hk0] at pw ⊢
    exact ⟨w,run.trans br,pw,by rw [← (show k=h by omega)];exact ru,
      fun r hr => gw r (fun e => hr (by simp_all only [List.mem_cons,List.mem_nil_iff,or_false];tauto)),mw⟩
  simp only [if_neg hk0] at pw ⊢
  obtain ⟨x,rx,px,x7,gx,mx⟩:=qLw hc w pw eb (k-1) ((gw _ (by decide)).trans base)
    (by rw [Nat.sub_add_cancel (by omega)];exact ru)
  have hf2 : fetch im x=some (.base (.SW .x7 .x15 20)) :=
    (CodeAt.fetch_at hc 7 0x00f3aa23#32 rfl x px).trans rfl
  have gx' : GB [.x6,.x7,.x29] s x:=gw.trans gx (by decide) (by decide)
  obtain ⟨y,ry,py,gy,sy⟩:=qLo x hf2 (p:=qLk eb k) (by rw [x7];exact IU _ 20)
    ((gx' _ (by decide)).trans idx) (by unfold qLk;omega) (by unfold qLk;omega)
  rw [px,BitVec.add_assoc] at py
  have hf3 : fetch im y=some (.base (.LHU .x6 .x28 0)) :=
    (CodeAt.fetch_at hc 8 0x000e5303#32 rfl y py).trans rfl
  obtain ⟨t,rt,pt,ht,gt,mt⟩:=loadHalf y hf3 (a:=p)
    (by rw [gy,gx' _ (by decide),ptr];exact IT _) (by omega) (by omega)
  refine ⟨t,(((run.trans br).trans rx).trans ry).trans rt,by rw [pt,py,BitVec.add_assoc];rfl,
    ?_,(show GB [.x6,.x7,.x29] s y from fun r hr => (gy r).trans (gx' r hr)).trans gt
      (by decide) (by decide),sy.frame (fun q => (mx q).trans (mw q)) mt⟩
  rw [ht,sy.1 _ (by omega) (by omega),if_neg (by unfold qLk;omega),
    if_neg (by unfold qLk;omega),← head]
  simp only [MachineState.getHalfword,mx,mw]
private theorem qLt (s : F7) (eb i : Nat)
  (ea : eb % 8=0) (hz : eb+24*i+24≤JG) :
  fld 32 s eb i=(s.getHalfword (ED (eb+24*i+20))).toNat:=by
 have hm : JG=2^24:=rfl
 have ha:=HM (show eb+24*i+20 < 2^64 by omega)
 have he : alignToDword (ED (eb+24*i+20))=ED (eb+24*i+16):=by
  apply IS
  rw [alignToDword_toNat,ha,HM (by omega)]
  omega
 rw [MachineState.getHalfword,he,byteOffset_eq,ha,show (eb+24*i+20)%8=4 by omega]
 simp [extractHalfword,fld,lw,Nat.shiftRight_eq_div_pow]
def Entries (s : F7) (eb : Nat) (es : List PEnt) : Prop :=
 EntsAt s eb es ∧ ∀ i < es.length,fld 48 s eb i=0
def Payload (s t : F7) (eb n : Nat) : Prop :=
 ∀ i < n,t.getMem (ED (eb+24*i))=s.getMem (ED (eb+24*i)) ∧
  t.getMem (ED (eb+24*i+8))=s.getMem (ED (eb+24*i+8)) ∧
  lw t eb i % 2^32=lw s eb i % 2^32∧(fld 48 s eb i=0→fld 48 t eb i=0)
theorem Payload.entries {s t : F7} {eb n : Nat} {es : List PEnt}
   (h : Payload s t eb n) (le : es.length≤n) (e : Entries s eb es) :
   Entries t eb es:=by
 constructor
 · intro i hi
   obtain ⟨a,b,c,_⟩:=h i (by omega)
   simp only [EntAt,Val,a,b,c]
   exact e.1 i hi
 · exact fun i hi => (h i (by omega)).2.2.2 (e.2 i hi)
theorem Payload.trans {s t u : F7} {eb n : Nat}
  (h : Payload s t eb n) (g : Payload t u eb n) : Payload s u eb n:=by
 intro i hi
 obtain ⟨a,b,c,d⟩:=h i hi
 obtain ⟨a',b',c',d'⟩:=g i hi
 exact ⟨a'.trans a,b'.trans b,c'.trans c,d' ∘ d⟩
theorem payload_of_mem {s t : F7} {eb n : Nat}
  (h : ∀ a,eb≤a→a < eb+24*n →
   t.getMem (ED a)=s.getMem (ED a)) : Payload s t eb n:=by
 intro i hi
 unfold fld lw
 rw [h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega)]
 exact ⟨rfl,rfl,rfl,id⟩
private theorem qLp (s : F7) (a d : Nat) (ha : a%8=0)
  (hz : a+8≤JG) (hd : d < 4) :
  (s.getHalfword (ED (a+2*d))).toNat =
   (s.getMem (ED a)).toNat / 2^(16*d) % 65536:=by
 have hm : JG=2^24:=rfl
 have ha':=HM (show a+2*d < 2^64 by omega)
 have he : alignToDword (ED (a+2*d))=ED a:=by
  apply IS
  rw [alignToDword_toNat,ha',HM (by omega)]
  omega
 rw [MachineState.getHalfword,he,byteOffset_eq,ha',show (a+2*d)%8/2=d by omega]
 simp [extractHalfword,Nat.shiftRight_eq_div_pow,Nat.mul_comm d 16]
private theorem qLn {s t : F7} {eb j k : Nat}
   (ea : eb%8=0) (hz : eb+24*(j+1)≤JG) (hj : j < 65535)
   (patch : Store s t (eb+24*k+20) (j+1)) : Payload s t eb (j+1):=by
 have hm : JG=2^24:=rfl
 intro i hi
 let a:=eb+24*i+16
 have aa : a%8=0:=by unfold a;omega
 have az : a+8≤MEMORY_BYTES:=by unfold a;omega
 have h (d : Nat) (hd : d < 4):=patch.1 (a+2*d) (by omega) (by omega)
 have h' (d : Nat) (hd : d < 4):=by
   have e:=h d hd
   rw [qLp t a d aa az hd,qLp s a d aa az hd] at e
   exact e
 have h0:=h' 0 (by decide)
 have h1:=h' 1 (by decide)
 have h3:=h' 3 (by decide)
 dsimp only [a] at h0 h1 h3
 rw [if_neg (by omega),if_neg (by omega)] at h0 h1
 rw [if_neg (by omega)] at h3
 refine ⟨patch.2 _ ?_,patch.2 _ ?_,?_,?_⟩
 · rw [HM (by omega)];omega
 · rw [HM (by omega)];omega
 · unfold lw;omega
 · unfold fld lw;split at h3 <;> omega
theorem qLs (hc : HJ im pc publishCode) (s : F7)
   (hp : s.pc=pc) (p eb j : Nat) (xs : List Nat)
   (pa : p % 4=0) (ea : eb % 8=0) (sep : eb+24*(j+1)≤p) (hz : p+4≤JG)
   (ptr : s.getReg .x28=ED p) (base : s.getReg .x16=ED eb)
   (idx : s.getReg .x15=ED (j+1)) (hj : j < 65535)
   (q : Queue s p eb xs) (le : ∀ k ∈ xs,k < j) :
   ∃ t,Steps im s (if xs=[] then 7 else 13) (if xs=[] then 7 else 13) t ∧
     t.pc=pc+56∧GB [.x6,.x7,.x29] s t ∧
     MemEqOutside [(eb,eb+24*j),(p-p%8,p-p%8+8)] s t∧Publish s t p eb j∧Payload s t eb (j+1):=by
 let k:=hd1 xs.reverse
 let h:=hd1 xs
 have hk : k≤j:=hd1_lt fun i hi => le i (List.mem_reverse.mp hi)
 have hh : h≤j:=hd1_lt le
 have z (l : List Nat) : hd1 l=0↔l=[]:=by cases l <;> simp [hd1]
 have z1 : k=0↔xs=[]:=by simp [k,z]
 have z2 : h=0↔xs=[]:=z xs
 obtain ⟨u,ru,pu,head,gu,mu⟩:=qLx hc s hp p eb j h k pa ea sep hz ptr base idx
   q.1 q.2.1 hk (z1.trans z2.symm)
 obtain ⟨v,rv,pv,v7,gv,mv⟩:=slot_pack hc u pu (j+1) h (by omega) (by omega)
   ((gu _ (by decide)).trans idx) head
 have gv' : GB [.x6,.x7,.x29] s v:=gu.trans gv (by decide) (by decide)
 have hf : fetch im v=some (.base (.SW .x28 .x7 0)) :=
   (CodeAt.fetch_at hc 13 0x007e2023#32 rfl v pv).trans rfl
 obtain ⟨t,rt,pt,gt,mt⟩:=qLo v hf (p:=p)
   (by rw [gv' _ (by decide),ptr];exact IT _) v7 pa hz
 have st:=mt.frame (s:=u) (t:=t) mv (fun _ => rfl)
 have f (a : Nat) (ha : a%2=0) (az : a < JG) (lo : eb+24*j≤a) :
     (u.getHalfword (ED a)).toNat=(s.getHalfword (ED a)).toNat:=by
   split at mu
   · rw [MachineState.getHalfword,mu];rfl
   · rw [mu.1 a ha az,if_neg (by unfold qLk;omega),if_neg (by unfold qLk;omega)]
 refine ⟨t,?_,by rw [pt,pv,BitVec.add_assoc];rfl,
   fun r hr => (gt r).trans (gv' r hr),?_,⟨?_,?_,?_,?_⟩,?_⟩
 · have step:=(ru.trans rv).trans rt
   simp only [z1,z2] at step
   split <;> rename_i hl <;> simpa [hl] using step
 · intro a ha
   rw [st.2 a (ha (p-p%8,p-p%8+8) (by simp))]
   split at mu
   · exact mu a
   · have h' : a.toNat < eb∨eb+24*j≤a.toNat:=ha (eb,eb+24*j) (by simp)
     apply mu.2
     unfold qLk
     omega
 · rw [st.1 p (by omega) (by omega),if_pos rfl,q.1]
   change _=if h=0 then j+1 else h
   split <;> omega
 · rw [st.1 _ (by omega) (by omega),if_neg (by omega),if_pos rfl]
   rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by split <;> omega)]
   omega
 · intro a ha az lo far
   apply IS
   rw [st.1 a ha az,if_neg (by omega),if_neg (by omega),f a ha az (by omega)]
 · intro i hi
   rw [qLt _ _ _ ea (by omega),qLt s _ _ ea (by omega),q.2.1,
     st.1 _ (by omega) (by omega),if_neg (by omega),if_neg (by omega)]
   change _=if k=i+1 then _ else _
   split at mu
   · rw [if_neg (by omega),MachineState.getHalfword,mu];rfl
   · rw [mu.1 _ (by omega) (by omega)]
     unfold qLk
     split_ifs <;> omega
 · refine Payload.trans (t:=u) ?_ (payload_of_mem ?_)
   · split at mu
     · exact payload_of_mem fun a _ _ => mu _
     · exact qLn ea (by omega) hj mu
   · intro a _ _
     have hm : JG=2^24:=rfl
     apply st.2
     rw [HM (by omega)]
     omega
def readPublishCode:=qLl ++ publishCode
theorem Queues.low {s u : F7} {b m side eb n : Nat} {es : List PEnt}
  (q : Queues s b m side eb es n) (lo : 0x700000≤eb) (bound : eb+24*n≤b)
  (hi : b+8*m≤JG) (side2 : side < 2)
  (mem : ∀ a : Word,0x700000≤a.toNat→u.getMem a=s.getMem a) :
  Queues u b m side eb es n:=by
 intro x hx
 have hm : JG=2^24:=rfl
 have keep (d : Nat) (hd : d≤2) :
    u.getHalfword (ED (slot b x side+d)) =
    s.getHalfword (ED (slot b x side+d)):=by
  rw [MachineState.getHalfword,mem]
  · rfl
  unfold slot
  rw [alignToDword_toNat,HM (by omega)]
  omega
 refine ⟨(congrArg BitVec.toNat (keep 0 (by decide))).trans (q x hx).1,
  (congrArg BitVec.toNat (keep 2 (by decide))).trans (q x hx).2.1,Chain.congr ?_ (q x hx).2.2⟩
 intro i hi'
 have:=List.mem_range.mp (List.mem_filter.mp hi').1
 unfold fld lw
 rw [mem]
 rw [HM (by omega)]
 omega
theorem Publish.sibling {s t : F7} {b m side eb j x other n : Nat} {es : List PEnt}
  (w : Publish s t (slot b x side) eb j) (q : Queues s b m (1-side) other es n)
  (ba : b%8=0) (hi : b+8*m≤JG) (hs : side < 2)
  (be : eb+24*(j+1)≤b)
  (keep : ∀ i < n,fld 32 t other i=fld 32 s other i) :
  Queues t b m (1-side) other es n:=by
 intro y hy
 have g (d : Nat) (hd : d=0∨d=2) :
   t.getHalfword (ED (slot b y (1-side)+d)) =
   s.getHalfword (ED (slot b y (1-side)+d)):=by
  apply w.other <;> unfold slot <;> omega
 exact ⟨(congrArg BitVec.toNat (g 0 (Or.inl rfl))).trans (q y hy).1,
  (congrArg BitVec.toNat (g 2 (Or.inr rfl))).trans (q y hy).2.1,
  Chain.congr (fun i h => keep i (List.mem_range.mp (List.mem_filter.mp h).1)) (q y hy).2.2⟩
theorem read_publish_data (hc : HJ im pc readPublishCode) (s : F7) (hp : s.pc=pc)
   (a m b eb other : Nat) (hm : 0 < m) (hu : m≤2^20)
   (ba : b%8=0) (hi : b+8*m≤JG)
   (ea : eb%8=0) (lo : 0x700000≤eb) (lo' : 0x700000≤other)
   (row : RowAt s a m b) (base : s.getReg .x9=ED a)
   (X Y : List PEnt) (st nl nr : Nat)
   (hl : nl≤X.length) (hr : nr≤Y.length)
   (he : st / 2 < if st % 2=0 then nl else nr)
   (par : s.getReg .x17=ED (st%2))
   (ptr : s.getReg .x16=ED eb) (idx : s.getReg .x15=ED (st/2+1))
   (small : st/2 < 65535) (fresh : fld 32 s eb (st/2)=0) :
   let es:=if st%2=0 then X else Y
   let ds:=if st%2=0 then Y else X
   let n:=if st%2=0 then min (st/2) nr else min (st/2+1) nl
   let v:=(es.getD (st/2) default).v
   let x:=v.toNat % m
   let p:=slot b x (st%2)
   eb+24*(st/2+1)≤b→ other+24*(if st%2=0 then nr else nl)≤b →
   (eb+24*(st/2+1)≤other∨other+24*(if st%2=0 then nr else nl)≤eb) →
   Queues s b m (st%2) eb es (st/2)→Queues s b m (1-st%2) other ds n →
   InMerkle v∨m=1→s.getReg .x13=nodeLo0 v→s.getReg .x14=nodeLo1 v →
   ∃ t k,(k=7∨k=13)∧Steps im s (18+k) (30+k) t∧t.pc=pc+128 ∧
    GB [.x6,.x7,.x13,.x14,.x17,.x28,.x29] s t ∧
    MemEqOutside [(a+24,a+40),(eb,eb+24*(st/2)),(p-p%8,p-p%8+8)] s t ∧
    Queues t b m (st%2) eb es (st/2+1)∧Queues t b m (1-st%2) other ds n ∧
    (extractWord32 (t.getMem (ED (a+24))) 1).toNat=(st+1)%2 ∧
    extractWord32 (t.getMem (ED (a+24))) 0 =
     extractWord32 (s.getMem (ED (a+24))) 0 ∧
    Payload s t eb (st/2+1) ∧
    ∃ xs,(extractWord32 (t.getMem (ED (a+32))) 0).toNat=hd1 xs ∧
     Chain 32 t other xs∧newP m (X.take nl) (Y.take nr) st=xs.map
      (fun k => if st%2=0 then (st/2,k) else (k,st/2)):=by
 intro es ds n v x p be be' sep own opp hv low high
 have mem : JG=2^24:=rfl
 have ha:=row.bound
 have hn : n≤ if st%2=0 then nr else nl:=by unfold n;split <;> omega
 have lt : x < m:=Nat.mod_lt _ hm
 have bp : b≤p∧p+4≤b+8*m∧p%4=0:=by unfold p slot;omega
 have ci : HJ im pc qLl:=by
   have h:=CodeAt.sub hc 0 18 (by decide)
   rwa [show pc+ED (4*0)=pc from IT pc] at h
 have cp : HJ im (pc+72) publishCode:=CodeAt.sub hc 18 14 (by decide)
 obtain ⟨u,ru,pu,sel,par',cnt,gu,mu,xs,head,links,eq⟩ :=
   read_prefix ci s hp a m b other hm hu ba hi lo' (by omega) row base X Y st nl nr hl hr he
    par small opp hv low high
 have keep (q : Word) (hq : 0x700000≤q.toNat) : u.getMem q=s.getMem q :=
   mu q (by simp;omega)
 have own':=own.low lo (by omega) hi (by omega) keep
 have opp':=opp.low lo' (by omega) hi (by omega) keep
 obtain ⟨t,rt,pt,gt,mt,write,data⟩:=qLs cp u pu p eb (st/2) _ bp.2.2 ea (by omega)
   (by omega) sel ((gu _ (by decide)).trans ptr) ((gu _ (by decide)).trans idx)
   small (own' x lt) (fun _ h => List.mem_range.mp (List.mem_filter.mp h).1)
 have far (i : Nat) (hi' : i < if st%2=0 then nr else nl) :
    fld 32 t other i=fld 32 u other i:=by
   unfold fld lw
   rw [mt]
   simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
   rw [HM (by omega)]
   omega
 have below (d : Nat) (hd : d≤32) :
    t.getMem (ED (a+d))=u.getMem (ED (a+d)):=by
   apply mt
   simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
   rw [HM (by omega)]
   omega
 refine ⟨t,_,by split <;> simp,ru.trans rt,by rw [pt,BitVec.add_assoc];rfl,
   gu.trans gt (by decide) (by decide),?_,qLm ba (by omega) be hi hm own' ?_ write,
   write.sibling opp' ba hi (by omega) be (fun i h => far i (by omega)),
   by rw [below _ (by decide),par'],by rw [below _ (by decide),cnt],?_,xs,
   by rw [below _ (by decide),head],Chain.congr ?_ links,eq⟩
 · intro q h
   exact (mt q (fun r hr => h r (List.mem_cons_of_mem _ hr))).trans
    (mu q (fun r hr => h r (by simp only [List.mem_singleton] at hr;subst r;simp)))
 · unfold fld lw at fresh ⊢
   rw [keep _ (by rw [HM (by omega)];omega),fresh]
 · refine Payload.trans (payload_of_mem ?_) data
   intro a' h' z'
   apply keep
   rw [HM (by omega)]
   omega
 · intro i h
   apply far
   have hh:=mem_newP (b:=m) (X:=X.take nl) (Y:=Y.take nr) (s:=st)
    (p:=if st%2=0 then (st/2,i) else (i,st/2)) (by rw [eq];exact List.mem_map_of_mem h)
   split <;> rename_i h0 <;> simp [h0] at hh <;> omega
end ShrincsGolfCandidate.S2769.Machine.Sr.Packed
