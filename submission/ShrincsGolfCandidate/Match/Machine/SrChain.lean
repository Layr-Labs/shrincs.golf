import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.SearchUP
local notation "ED"=>BitVec.ofNat 64
local notation "F7"=>RiscvZkvm.Rv64.MachineState
local notation "HJ"=>ShrincsGolfCandidate.M167_2832.Machine.Rv.CodeAt
section E1SrShared
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
scoped notation "srTabLo" => (0x5b8000 : Nat)
scoped notation "srTabHi" => (0xdd3000 : Nat)
scoped notation "srEntHi" => (0x58c000 : Nat)
example : MS_TAB=srTabLo∧MS_TAB_END=srTabHi:=⟨rfl,rfl⟩
example : MS_ENT_END=srEntHi∧MS_SB=srEntHi:=⟨rfl,rfl⟩
structure SrShared (image : Image) (b : Word) : Prop where
 go : HJ image (b - 64#64) CODE_ms_go
 base : HJ image (ad b 361) CODE_ms_base
 kids : HJ image (ad b 366) CODE_ms_kids
 htip : HJ image (ad b 396) (if b=SG_PC_ms_search then CODE_SG_ms_htip else CODE_ms_htip)
 site : b=SG_PC_ms_search∨b=KG_PC_ms_search
 fix : HJ image (if b=SG_PC_ms_search then SG_PC_ms_fix else KG_PC_ms_fix) CODE_ms_fix
 pad : HJ image (if b=SG_PC_ms_search then SG_PC_tip_pad else KG_PC_tip_pad)
  (if b=SG_PC_ms_search then CODE_SG_tip_pad else CODE_KG_tip_pad)
 few : HJ image (if b=SG_PC_ms_search then SG_PC_ms_f else KG_PC_ms_f)
  (if b=SG_PC_ms_search then CODE_SG_ms_f else CODE_KG_ms_f)
 append : HJ image (ad b 420) CODE_ms_append
 link : HJ image (ad b 434) CODE_ms_link
 mark : HJ image (ad b 467) CODE_ms_mark
 pair : HJ image (ad b 573) CODE_ms_pair
 next : HJ image (ad b 583) CODE_ms_next_pair
 read : HJ image (ad b 601) CODE_ms_read
 hout : HJ image (ad b 643) CODE_hout_nodem
 merge : HJ image (ad b 656) CODE_hash_merge_m
structure SrAt (image : Image) (b : Word) : Prop extends SrShared image b where
 search : HJ image b CODE_ms_search
 hjoin : HJ image (ad b 381) CODE_ms_hjoin
 twins : HJ image (ad b 495) CODE_ms_twins
structure SrAtSign (image : Image) (b : Word) : Prop extends SrShared image b where
 search : HJ image b CODE_SG_ms_search
 hjoin : HJ image (ad b 381) CODE_SG_ms_hjoin
 twins : HJ image (ad b 495) CODE_SG_ms_twins
namespace TopE
end TopE
structure Inputs where
 ends : List (List Node):=[]
 pairs : Nat→Node × Node:=fun _ => (0,0)
structure Tab where
 tip0 : Nat
 extra : Nat
 R : Nat
 few : Bool
 w : Nat→Nat→Word
 eb : Nat→Nat
 lb : Nat→Nat
 ub : Nat→Nat
 bt : Nat→Nat
 cap : Nat→Nat
 F : Nat
 tb : Nat
 hp : Nat
 x2 : Word
 inputs : Inputs
namespace Tab
variable (T : Tab)
def inp (i : Nat):=T.inputs.pairs i
def Nd (i : Nat) : Prop:=2≤ i∧i < 2*T.tip0
def room (i : Nat) : Nat:=if i < T.tip0 then 2*T.cap i else T.R
def row (i : Nat) : Nat:=T.tb+64*i.log2
def sa (i : Nat) : Nat:=0x110000+32*i
def hdJ (i : Nat) : Word:=(ED i <<< 16)+T.w i.log2 6
def packed (i : Nat) : Prop:=T.tip0=412∧206≤ i∧i < 256
instance (i : Nat) : Decidable (T.packed i):=by unfold packed;infer_instance
def shift (i : Nat) : Word:=if T.packed i then 3 else T.w i.log2 5
def bias (i j : Nat) : Word:=(if T.packed i then 24720 else 0)+T.w i.log2 j
def capW (i : Nat) : Word :=
 if T.packed i then 12 else if T.tip0=992∧496≤ i∧i < 512 then 9 else T.w i.log2 2
def mask (i : Nat) : Word :=
 if T.packed i then 0 else if T.tip0=992∧496≤ i∧i < 512 then 0 else T.w i.log2 3
end Tab
def Own (T : Tab) (j a : Nat) : Prop :=
 (Tab.sa j≤a∧a < Tab.sa j+32) ∨
 (T.Nd j∧((T.eb j≤a∧a < T.eb j+24*T.room j)∨(T.lb j≤a∧a < T.lb j+8*2 ^ T.bt j)∨(T.ub j≤a∧a < T.ub j+8*2 ^ T.bt j)))
def Scr (T : Tab) (a : Nat) : Prop:=(0x1000≤a∧a < 0x1060)∨(T.F+112≤a∧a < T.F+144)
structure TabOK (T : Tab) : Prop where
 tip0 : 2≤T.tip0∧T.tip0≤1024
 R : 1≤T.R∧T.R < 2 ^ 9
 F : T.F % 8=0∧srTabHi≤T.F∧T.F+144≤MEMORY_BYTES
 tb : T.tb % 8=0∧T.tb+64*(2+T.extra)≤MEMORY_BYTES
 hp : T.hp % 8=0∧T.hp+64*T.tip0≤0x110000
 stageSep : T.hp+64*T.tip0≤0x70000∨0x88000≤T.hp
 eb : ∀ i,T.Nd i→T.w i.log2 1*ED i+T.w i.log2 0=ED (T.eb i)∧T.eb i % 8=0∧0x190000≤T.eb i∧T.eb i+24*T.room i≤srEntHi
 cap : ∀ i,T.Nd i→T.capW i=ED (T.cap i)∧1≤T.room i∧T.room i < 2 ^ 16
 bt : ∀ i,T.Nd i→T.bt i≤20∧T.bt (i ^^^ 1)=T.bt i∧if i < T.tip0 then T.mask i=ED (2 ^ T.bt i - 1) else T.bt i=0
 sh : ∀ i,T.Nd i→(T.w i.log2 5).toNat < 64
 lb : ∀ i,T.Nd i→(ED i <<< (T.shift i).toNat)+T.bias i 4=ED (T.lb i)∧T.lb i % 8=0∧srTabLo≤T.lb i∧T.lb i+8*2 ^ T.bt i≤srTabHi
 ub : ∀ i,T.Nd i→(ED i <<< (T.shift i).toNat)+T.bias i 7=ED (T.ub i)∧T.ub i % 8=0∧srTabLo≤T.ub i∧T.ub i+8*2 ^ T.bt i≤srTabHi
 sep : ∀ i j a,1≤ i→i < 2*T.tip0→1≤j→j < 2*T.tip0→Own T i a→Own T j a→i=j
 lu : ∀ i,T.Nd i→4≤ i→T.lb i+8*2 ^ T.bt i≤T.ub i∨T.ub i+8*2 ^ T.bt i≤T.lb i
 tbo : ∀ a,T.tb≤a→a < T.tb+64*(2+T.extra) → ¬ Scr T a∧(a < 0x110000∨srTabHi≤a)
 hpo : 0x1060≤T.hp
 depth : ∀ i,T.Nd i→i.log2 < 2+T.extra
def Staged (T : Tab) (s : F7) : Prop :=
 T.few=false → ∀ lf < T.tip0, ∀ j < 3,NodeAt s (ED (0x70000+96*lf+32*j))
  ((T.inputs.ends.getD lf []).getD j 0)
theorem Staged.frame {T : Tab} {s t : F7} (h : Staged T s) (hT : TabOK T)
   (keep : ∀ a,0x70000≤a→a < 0x88000→t.getMem (ED a)=s.getMem (ED a)) :
   Staged T t:=by
 intro few lf hl j hj
 have:=hT.tip0
 obtain ⟨e0,e1,e2⟩:=h few lf hl j hj
 refine ⟨(keep _ (by omega) (by omega)).trans e0, ?_, ?_⟩
 · rw [ad8] at e1 ⊢;exact (keep _ (by omega) (by omega)).trans e1
 · rw [ad8] at e2 ⊢;exact (keep _ (by omega) (by omega)).trans e2
structure Env (T : Tab) (s : F7) : Prop where
 sp : s.getReg .x2=ED T.F
 s2 : s.getReg .x18=T.x2
 s3 : s.getReg .x19=ED T.hp
 s4 : s.getReg .x20=ED T.tip0
 s5 : s.getReg .x21=ED T.R
 s6 : s.getReg .x22=ED 0x110000
 s7 : s.getReg .x23=if T.few then 127#64 else 0#64
 tab : ∀ d < 2+T.extra, ∀ k < 8,s.getMem (ED (T.tb+64*d+8*k))=T.w d k
 inp : Staged T s
def AtN (T : Tab) (s : F7) (i : Nat) : Prop:=s.getReg .x8=ED i∧s.getReg .x9=ED (T.row i)
def AtS (T : Tab) (s : F7) (i n : Nat) : Prop:=AtN T s i∧s.getReg .x24=ED (Tab.sa i)∧s.getReg .x25=ED n
def IsAsk (q : Node→Node→Query) (hd w1 : Word) : Prop :=
 ∃ kind layer w i1 i2 st,hd=packHdr0 0 kind layer i1 i2 st 0∧w1=ED w ∧ ∀ a b,q a b=wireCircuit 1 le_rfl kind layer w i1 i2 st [a,b]
def TipAsk (T : Tab) (i n : Nat) (q : Node→Node→Query) : Prop :=
 T.few=false ∧ ∃ l tree x lf : Nat,l < 4∧n < 128∧x < 2048 ∧
  T.x2=ED tree ∧
  T.w i.log2 6+(ED i <<< 16)+18446744073709551360#64 =
   ED (256+l*4096+x*65536) ∧
  lf=x+(x - (i - T.tip0))∧lf < T.tip0 ∧
  (T.inputs.ends.getD lf []).length=3 ∧
  ∀ a b,q a b=Scheme.Fold.wireFoldLeaf l tree lf n (T.inputs.ends.getD lf [])
def Fits (T : Tab) (c : Ctx) : Tr→Nat→Nat→Nat→Prop
  | .tip r,i,k,x => T.tip0≤ i∧i < 2*T.tip0∧r=T.R∧c.lv k x=T.inp i ∧ ∀ n < T.R,TipAsk T i n (c.ask k x n)
  | .join b n l r,i,k,x => 1≤ i∧i < T.tip0∧(i≠1→n=T.cap i∧IsAsk (c.ask k x 0) (T.hdJ i) T.x2)∧T.bt (2*i)=b∧l.cap=r.cap ∧
      Fits T c l (2*i) (k - 1) (2*x)∧Fits T c r (2*i+1) (k - 1) (2*x+1)
def Val (s : F7) (a : Nat) (v : Node) : Prop:=s.getMem (ED a)=nodeLo0 v∧s.getMem (ED (a+8))=nodeLo1 v∧nodeHiBit v=0
def lw (s : F7) (eb j : Nat) : Nat:=(s.getMem (ED (eb+24*j+16))).toNat
def fld (f : Nat) (s : F7) (eb j : Nat) : Nat:=lw s eb j / 2 ^ f % 2 ^ 16
def EntAt (s : F7) (eb j : Nat) (e : PEnt) : Prop:=Val s (eb+24*j) e.v∧lw s eb j % 2 ^ 32=e.li+2 ^ 16*e.ri∧e.li < 2 ^ 16∧e.ri < 2 ^ 16
def EntsAt (s : F7) (eb : Nat) (es : List PEnt) : Prop := ∀ j < es.length,EntAt s eb j (es.getD j default)
def hd1 : List Nat→Nat
 | [] => 0
 | j :: _ => j+1
def Chain (f : Nat) (s : F7) (eb : Nat) : List Nat→Prop
 | [] => True
 | j :: l => fld f s eb j=hd1 l∧Chain f s eb l
def Bkt (f : Nat) (s : F7) (a eb : Nat) (l : List Nat) : Prop :=
 s.getMem (ED a)=ED (hd1 l+2 ^ 32*hd1 l.reverse)∧Chain f s eb l
def inB (b : Nat) (es : List PEnt) (L : List Nat) (x : Nat) : List Nat:=L.filter fun j => (es.getD j default).v.toNat % 2 ^ b == x
def Bkts (f : Nat) (s : F7) (a eb b : Nat) (es : List PEnt) (L : List Nat) : Prop := ∀ x < 2 ^ b,Bkt f s (a+8*x) eb (inB b es L x)
def Twin (es : List PEnt) (j : Nat) : Prop:=1 < (es.map PEnt.v).count (es.getD j default).v
structure NodeL (T : Tab) (s : F7) (i rd : Nat) (es : List PEnt) : Prop where
 cnt : s.getMem (ED (Tab.sa i))=ED es.length
 room : es.length≤T.room i
 le : rd≤es.length
 ents : EntsAt s (T.eb i) es
 nx : ∀ j < es.length,rd≤j→fld 32 s (T.eb i) j=0
 us : ∀ j < es.length,fld 48 s (T.eb i) j=0∨fld 48 s (T.eb i) j=1∧Twin es j
 bk : Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)
def WaitAt (T : Tab) (s : F7) (i st : Nat) (q : List (Nat × Nat)) : Prop :=
 ∃ e ps,q=ps.map (fun j => if st % 2=1 then (e,j) else (j,e))∧s.getMem (ED (Tab.sa i+16))=ED e ∧
  s.getMem (ED (Tab.sa i+24))=ED (hd1 ps)∧Chain 32 s (T.eb (2*i+st % 2)) ps
def LazyAt (T : Tab) (s : F7) : Tr→Nat→Nat→PSt→Prop
  | .tip r,i,rd, .tip es => NodeL T s i rd es∧es.length≤r ∧ ∀ e ∈ es,e.li=0∧e.ri=0
  | .join _ _ tl tr,i,rd, .join es l r st q => (i≠1→NodeL T s i rd es) ∧
      s.getMem (ED (Tab.sa i+8))=ED st∧WaitAt T s i st q ∧
      (∀ e ∈ es,e.li < l.es.length∧e.ri < r.es.length)∧(∀ p ∈ q,p.1 < l.es.length∧p.2 < r.es.length) ∧
      LazyAt T s tl (2*i) (min ((st+1) / 2) l.es.length) l∧LazyAt T s tr (2*i+1) (min (st / 2) r.es.length) r
  | _,_,_,_ => False
def Even : Tr→PSt→Prop
 | .tip r, .tip es => es.length≤r
 | .join _ n tl tr, .join es l r st _ => es.length≤n∧l.es.length=(st+1) / 2∧r.es.length=st / 2∧Even tl l∧Even tr r
 | _,_ => False
structure DoneAt (T : Tab) (s : F7) (i : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
 cnt : s.getMem (ED (Tab.sa i))=ED es.length
 full : s.getMem (ED (Tab.sa i+8))=ED nF
 room : es.length≤T.room i
 le : nF≤es.length
 ents : EntsAt s (T.eb i) es
 lt : ∀ j ∈ us,j < es.length
 bk : Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us
def Sub (i j : Nat) : Prop := ∃ k,j / 2 ^ k=i
def Chg (T : Tab) (S : Nat→Prop) (s t : F7) : Prop :=
 ∀ a < MEMORY_BYTES,¬ Scr T a→(∀ j,1≤j→j < 2*T.tip0→S j → ¬ Own T j a)→t.getMem (ED a)=s.getMem (ED a)
def Amt (image : Image) (s : F7) {α : Type} (i : OracleComp HashSpec α) (K : Nat) (Q : F7 → α → Nat→Nat→Prop) : Prop :=
 SimRun image s i K fun t a c => ∃ k≤K,c.steps≤k∧c.cycles≤ORACLE_QUERY_RISCV_CYCLES*c.blocks+k∧Q t a k c.blocks
variable {image : Image} {α β : Type} {s t : F7}
theorem Amt.mono {i : OracleComp HashSpec α} {K K' : Nat} {Q Q' : F7 → α → Nat→Nat→Prop} (h : Amt image s i K Q) (hK : K≤K')
  (hQ : ∀ t a k n,k≤K→Q t a k n→Q' t a k n) : Amt image s i K' Q' :=
 SimRun.conseq h hK fun t a _ ⟨k,h0,h1,h2,h3⟩ _ => ⟨k,h0.trans hK,h1,h2,hQ t a k _ h0 h3⟩
theorem Amt.pure {a : α} {K : Nat} {Q : F7 → α → Nat→Nat→Prop} (h : Q s a 0 0) : Amt image s (pure a) K Q :=
 (SimRun.of_steps_val a (Steps.refl s)).conseq (Nat.zero_le K) fun t b c ⟨ht,hb,hc⟩ _ => by subst ht hb hc;exact ⟨0,Nat.zero_le _,le_rfl,by simp,h⟩
theorem Amt.steps {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat} {Q : F7 → α → Nat→Nat→Prop} (hs : Steps image s n cyc t) (h1 : n≤k1)
  (h2 : cyc≤k1) (h : Amt image t i K fun u a k m => Q u a (k1+k) m) : Amt image s i (k1+K) Q :=
 (SimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c',⟨k,h3,h4,h5,hq⟩,_,hc⟩ _ => by
  subst hc;exact ⟨k1+k,by omega,by simp only [ExecCost.add];omega,by simp only [ExecCost.add,Nat.zero_add];omega,by simpa [ExecCost.add] using hq⟩
theorem Amt.bind {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K M : Nat} {P : F7 → α → Nat→Nat→Prop}
  {Q : F7 → β → Nat→Nat→Prop} (h : Amt image s i K P) (hK : K≤M)
  (h' : ∀ t a k m,k≤K→P t a k m→Amt image t (j a) (M - k) fun u b k' m' => Q u b (k+k') (m+m')) : Amt image s (i >>= j) M Q:=by
 intro fuel hfuel γ cont R hcont
 rw [bind_assoc]
 apply h fuel (hK.trans hfuel) (fun a => j a >>= cont) R
 rintro t a c₁ ⟨⟨k,k0,k1,k2,hp⟩,o₁⟩ hst₁
 apply h' t a k _ k0 hp (fuel - c₁.steps) (by omega) cont
  (fun e b tb tc => R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks+tb) (c₁.calls+tc))
 rintro u b c₂ ⟨⟨k',l0,l1,l2,hq⟩,o₂⟩ hst₂
 have hc:=hcont u b (c₁.add c₂) ⟨⟨k+k',by omega,by simp only [ExecCost.add];omega,by simp only [ExecCost.add,Nat.mul_add];omega,hq⟩,o₁.bind o₂⟩
  (by simp only [ExecCost.add];omega)
 rw [Nat.sub_sub]
 refine hc.conseq ?_
 intro e g x y hr
 simpa [ExecCost.add,charge_charge,Nat.add_assoc] using hr
theorem Amt.run {i : OracleComp HashSpec α} {K B : Nat} {Q : F7 → α → Nat→Nat→Prop} (h : Amt image s i K Q) (hB : ∀ t a k m,Q t a k m→m≤B) :
  SimRun image s i K fun t a c => (∃ k m,k≤K∧Q t a k m)∧S2795.Machine.Specs.Cost c K B :=
 SimRun.conseq h le_rfl fun t a c ⟨k,h0,_,h2,h3⟩ _ => ⟨⟨k,_,h0,h3⟩,by omega,hB _ _ _ _ h3⟩
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrShared
section E1SrCall
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
variable {image : Image} {b : Word}
theorem adAdd (b : Word) (i j : Nat) : ad (ad b i) j=ad b (i+j):=by
 unfold ad;rw [BitVec.add_assoc,bv_ofNat_add,Nat.mul_add]
theorem adEven {code : List (BitVec 32)} (hc : HJ image b code) (i : Nat) : ad b i &&& ~~~1#64=ad b i :=
 S2795.Machine.MemPreds.bv_and_not_one_of_even (by
  have h4 : b.toNat % 4=0:=hc.2.1
  rw [ad,BitVec.toNat_add,BitVec.toNat_ofNat];omega)
theorem qJ8 {code : List (BitVec 32)} {off : BitVec 21} {w : BitVec 32} {i : Nat} (hc : HJ image b code) (hw : code[i]? = some w) (hd : decodeInstruction w=some (.base (.JAL .x1 off)))
   (s : F7) (hpc : s.pc=ad b i) :
   ∃ t,Steps image s 1 1 t∧t.pc=ad b i+signExtend21 off∧t.getReg .x1=ad b (i+1)∧RegsPreserved [.x1] s t ∧ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,Steps.of_jal_ra (off:=off) ((CodeAt.fetch_at hc i w hw s hpc).trans hd),by rw [← hpc];rfl, ?_,fun r hr => ?_,fun a => rfl⟩
 · rw [← adAdd b i 1,← hpc];rfl
 · rw [MachineState.getReg_setPC]
   have : r ≠ .x1:=by simpa using hr
   cases r <;> first | rfl | exact absurd rfl this
structure WalkAt (image : Image) (b : Word) (T : Tab) (d : Nat) : Prop extends SrShared image b where
 search : HJ image b (CODE_ms_search.take 101)
 path : (SrAt image b∧d=0)∨(SrAtSign image b∧b=SG_PC_ms_search∧T.few=false∧d=3)
variable {T : Tab} {d : Nat}
theorem SrAt.walk (hc : SrAt image b) (T : Tab) : WalkAt image b T 0 :=
 ⟨hc.toSrShared,by simpa using CodeAt.sub hc.search 0 101 (by decide),Or.inl ⟨hc,rfl⟩⟩
theorem SrAtSign.walk (hc : SrAtSign image SG_PC_ms_search) (hf : T.few=false) :
  WalkAt image SG_PC_ms_search T 3 :=
 ⟨hc.toSrShared,by
  have H:=CodeAt.sub hc.search 0 101 (by decide)
  rw [Nat.mul_zero,BitVec.add_zero] at H
  exact H,Or.inr ⟨hc,rfl,hf,rfl⟩⟩
theorem WalkAt.fee (hc : WalkAt image b T d) : d=0∨d=3 :=
 hc.path.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2.2.2)
private theorem jmp {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {off : BitVec 21}
  (hc : HJ image a code) (hw : code[j]? = some w)
  (hd : decodeInstruction w=some (.base (.JAL .x0 off)))
  (s : F7) (hp : s.pc=ad a j) (hz : ad a j+signExtend21 off=z) :
  Steps image s 1 1 (s.setPC z):=by
 have st:=ShrincsGolfCandidate.S2795.Machine.MemPreds.Steps.of_j ((CodeAt.fetch_at hc j w hw s hp).trans hd)
 rwa [hp,hz] at st
private theorem qJ9 {a z : Word} {code : List (BitVec 32)} {j : Nat} {w : BitVec 32} {off : BitVec 13}
  (hc : HJ image a code) (hw : code[j]? = some w)
  (hd : decodeInstruction w=some (.base (.BEQ .x23 .x0 off)))
  (s : F7) (hp : s.pc=ad a j) (hz : ad a j+signExtend13 off=z)
  (hf : s.getReg .x23=0#64) :
  Steps image s 1 1 (s.setPC z):=by
 refine Steps.step ((CodeAt.fetch_at hc j w hw s hp).trans hd) ?_ (Steps.refl _)
 simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hp,hz,hf,
  show s.getReg .x0=0#64 from rfl]
private theorem qJ5 {a : Word} {code : List (BitVec 32)} {j : Nat}
  (hc : HJ image a code) (hw : code[j]? = some 0x00000893#32)
  (s : F7) (hp : s.pc=ad a j) :
  Steps image s 1 1 ((s.setReg .x17 0#64).setPC (ad a (j+1))):=by
 have hf : fetch image s=some (.base (.ADDI .x17 .x0 0)):=(CodeAt.fetch_at hc j _ hw s hp).trans rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [← adAdd,← hp]
 rfl
theorem WalkAt.zero (hc : WalkAt image b T d) (s : F7) (hp : s.pc=ad (ad b 495) 3)
   (flag : s.getReg .x23=if T.few then 127#64 else 0#64) :
   Steps image s (1+d) (1+d) ((s.setReg .x17 0#64).setPC (ad (ad b 495) 4)):=by
 rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
 · exact qJ5 (j:=3) h.twins rfl s hp
 have body : HJ image SG_PC_ms_f CODE_SG_ms_f:=h.few
 have j:=jmp (j:=3) (z:=ad SG_PC_ms_f 130) h.twins rfl rfl s hp rfl
 have a:=qJ5 (j:=130) body rfl _ (show (s.setPC (ad SG_PC_ms_f 130)).pc=_ from rfl)
 have c:=qJ9 (j:=131) (z:=ad SG_PC_ms_f 167) body rfl rfl
   (((s.setPC (ad SG_PC_ms_f 130)).setReg .x17 0#64).setPC (ad SG_PC_ms_f 131)) rfl rfl
   (flag.trans (by rw [f];rfl))
 exact ((j.trans a).trans c).trans (jmp (j:=167) body rfl rfl _ rfl rfl)
private theorem qJ6 {a : Word} {code : List (BitVec 32)} {j : Nat}
  (hc : HJ image a code) (hw : code[j]? = some 0x00053603#32)
  (s : F7) (hp : s.pc=ad a j) (ok : Ok (s.getReg .x10)) :
  Steps image s 1 1 ((s.setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad a (j+1))):=by
 have hf : fetch image s=some (.base (.LD .x12 .x10 0)):=(CodeAt.fetch_at hc j _ hw s hp).trans rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [← adAdd,← hp]
 have v : memoryArgumentsValid s (.LD .x12 .x10 0)=true:=by
  change Ok (s.getReg .x10+0#64)
  rwa [BitVec.add_zero]
 simp only [ordinaryStep,if_pos v]
 change some ((s.setReg .x12 (s.getMem (s.getReg .x10+0#64))).setPC (s.pc+4))=_
 rw [BitVec.add_zero]
 rfl
theorem WalkAt.load (hc : WalkAt image b T d) (s : F7) (hp : s.pc=ad (ad b 381) 1)
   (flag : s.getReg .x23=if T.few then 127#64 else 0#64) (ok : Ok (s.getReg .x10)) :
   Steps image s (1+d) (1+d) ((s.setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad (ad b 381) 2)):=by
 rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
 · exact qJ6 (j:=1) h.hjoin rfl s hp ok
 have body : HJ image SG_PC_ms_f CODE_SG_ms_f:=h.few
 have j:=jmp (j:=1) (z:=ad SG_PC_ms_f 29) h.hjoin rfl rfl s hp rfl
 have a:=qJ6 (j:=29) body rfl (s.setPC (ad SG_PC_ms_f 29)) rfl ok
 have c:=qJ9 (j:=30) (z:=ad SG_PC_ms_f 107) body rfl rfl
   (((s.setPC (ad SG_PC_ms_f 29)).setReg .x12 (s.getMem (s.getReg .x10))).setPC (ad SG_PC_ms_f 30)) rfl rfl
   (flag.trans (by rw [f];rfl))
 exact ((j.trans a).trans c).trans (jmp (j:=107) body rfl rfl _ rfl rfl)
private theorem qJ2 {a : Word} {code : List (BitVec 32)} {j : Nat}
  (hc : HJ image a code) (hw : code[j]? = some 0x000fb823#32)
  (s : F7) (hp : s.pc=ad a j) (ok : Ok (s.getReg .x31+16#64)) :
  Steps image s 1 1 ((s.setMem (s.getReg .x31+16#64) 0#64).setPC (ad a (j+1))):=by
 have hf : fetch image s=some (.base (.SD .x31 .x0 16)):=(CodeAt.fetch_at hc j _ hw s hp).trans rfl
 refine Steps.step hf ?_ (Steps.refl _)
 rw [← adAdd,← hp]
 have v : memoryArgumentsValid s (.SD .x31 .x0 16)=true:=ok
 simp only [ordinaryStep,if_pos v]
 rfl
theorem WalkAt.clear (hc : WalkAt image b T d) (s : F7) (hp : s.pc=ad b 101)
   (flag : s.getReg .x23=if T.few then 127#64 else 0#64) (ok : Ok (s.getReg .x31+16#64)) :
   Steps image s (1+d) (1+d) ((s.setMem (s.getReg .x31+16#64) 0#64).setPC (ad b 102)):=by
 rcases hc.path with ⟨h,rfl⟩ | ⟨h,rfl,f,rfl⟩
 · exact qJ2 (j:=101) h.search rfl s hp ok
 have body : HJ image SG_PC_ms_f CODE_SG_ms_f:=h.few
 have j:=jmp (j:=101) (z:=ad SG_PC_ms_f 108) h.search rfl rfl s hp rfl
 have c:=qJ9 (j:=108) (z:=ad SG_PC_ms_f 128) body rfl rfl (s.setPC (ad SG_PC_ms_f 108))
   rfl rfl (flag.trans (by rw [f];rfl))
 have a:=qJ2 (j:=128) body rfl (s.setPC (ad SG_PC_ms_f 128)) rfl ok
 exact ((j.trans c).trans a).trans (jmp (j:=129) body rfl rfl _ rfl rfl)
theorem log2_lt {T : Tab} (h : TabOK T) {i : Nat} (hi : T.Nd i) : i.log2 < 2+T.extra:=h.depth i hi
theorem rowW {T : Tab} (h : TabOK T) {s : F7} (e : Env T s) {i k : Nat} (hi : T.Nd i) (hk : k < 8) : s.getMem (ED (T.row i+8*k))=T.w i.log2 k :=
 e.tab _ (log2_lt h hi) k hk
theorem rowOk {T : Tab} (h : TabOK T) {i k : Nat} (hi : T.Nd i) (hk : k < 8) : Ok (ED (T.row i+8*k)):=by
 have h1:=log2_lt h hi
 have h2:=h.tb
 exact ok (by unfold Tab.row;omega) (by unfold Tab.row;omega)
shrincs_block twRestore:=symRun {} ((CODE_ms_twins.drop 2).take 1) 0x1000#64 1
shrincs_block twArrays:=symRun {} ((CODE_ms_twins.drop 4).take 2) 0x1000#64 2
theorem WalkAt.twStart (hc : WalkAt image b T d) :
  HJ image (ad b 495) (CODE_ms_twins.take 3):=by
 rcases hc.path with ⟨h,_⟩ | ⟨h,_⟩ <;>
  have H:=CodeAt.sub h.twins 0 3 (by decide) <;> rw [Nat.mul_zero,BitVec.add_zero] at H <;> exact H
theorem WalkAt.twSetup (hc : WalkAt image b T d) (s : F7) (p : s.pc=ad (ad b 495) 2)
  (flag : s.getReg .x23=if T.few then 127#64 else 0#64) (v : Ok (s.getReg .x2+120#64)) :
  ∃ t,Stp image (ad b 495) (4+d) 6 [.x1,.x10,.x11,.x17] s t ∧
   t.getReg .x1=s.getMem (s.getReg .x2+120#64)∧t.getReg .x10=ED MS_SA ∧
   t.getReg .x11=ED MS_SB∧t.getReg .x17=0#64 ∧ ∀ a,t.getMem a=s.getMem a:=by
 have suf : HJ image (ad (ad b 495) 4) ((CODE_ms_twins.drop 4).take 2):=by
  rcases hc.path with ⟨h,_⟩ | ⟨h,_⟩ <;> exact CodeAt.sub h.twins 4 2 (by decide)
 have a:=symRun_reloc twRestore rfl (CodeAt.sub hc.twStart 2 1 (by decide)) s p
  (by simp only [Result.obligs,twRestore.res,Oblig.all,Oblig.holds,Addr.eval,E.eval];exact v)
 have p1 : twRestore.res.pc.eval s+(ad b 495+ED (4*2) - 0x1000#64)=ad (ad b 495) 3:=by
  dsimp only [twRestore.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 rw [p1] at a
 let u:=twRestore.res.st.toState s (ad (ad b 495) 3)
 let w:=(u.setReg .x17 0#64).setPC (ad (ad b 495) 4)
 have z:=hc.zero u rfl flag
 have r:=symRun_reloc twArrays rfl suf w rfl trivial
 have p2 : twArrays.res.pc.eval w+(ad (ad b 495) 4 - 0x1000#64)=ad (ad b 495) 6:=by
  dsimp only [twArrays.res,E.eval]
  exact bv_reloc_off _ _ _ _ rfl
 rw [p2] at r
 refine ⟨_,⟨((a.trans z).trans r).of_eq (by simp only [twRestore.res,twArrays.res];omega)
  (by simp only [twRestore.res,twArrays.res];omega),rfl,?_⟩,rfl,rfl,rfl,rfl,fun _ => rfl⟩
 intro reg hr
 cases reg <;> first | rfl | exact absurd (by decide) hr
def Run (image : Image) (s t : F7) (K : Nat) : Prop := ∃ n k,n≤k∧k≤K∧Steps image s n k t
def SameF (g : Nat) (s t : F7) (eb n : Nat) : Prop := ∀ k < n,fld g t eb k=fld g s eb k
section
variable (image : Image) (b : Word) (T : Tab)
def qJ7 : Prop := ∀ (s : F7) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)),s.pc=ad b 583→Env T s→1≤ i→i < T.tip0→AtN T s i →
 s.getReg .x24=ED (Tab.sa i)→s.getMem (ED (Tab.sa i+8))=ED st→WaitAt T s i st (p :: q) →
 (∀ r ∈ p :: q,r.1 < T.room (2*i)∧r.2 < T.room (2*i+1)) →
 s.getReg .x10=ED p.1→s.getReg .x11=ED p.2 →
 ∃ t,Run image s t 33∧t.pc=ad b 381∧t.getReg .x1=ad b 598∧t.getReg .x10=ED (T.eb (2*i)+24*p.1) ∧
  t.getReg .x11=ED (T.eb (2*i+1)+24*p.2)∧WaitAt T t i st q∧t.getMem (ED (T.F+128))=ED (p.1+2 ^ 16*p.2) ∧
  t.getMem (ED (T.F+136))=s.getReg .x1∧RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s t ∧
  MemEqOutside [(T.F+128,T.F+144),(Tab.sa i+24,Tab.sa i+32)] s t
def ReadSpec : Prop := ∀ (s : F7) (i c d st j rd n : Nat) (es es' : List PEnt),s.pc=ad b 601→Env T s→1≤ i→i < T.tip0→c=2*i+st % 2→d=2*i+(st+1) % 2 →
 AtN T s c→s.getReg .x10=ED j→s.getMem (ED (Tab.sa i))=ED n→s.getMem (ED (Tab.sa i+8))=ED st →
 NodeL T s c j es→j < es.length→NodeL T s d rd es' →
 ∃ t,Run image s t 109∧AtS T t i n∧NodeL T t c (j+1) es∧NodeL T t d rd es'∧t.getMem (ED (Tab.sa i))=ED n ∧
  t.getMem (ED (Tab.sa i+8))=ED (st+1) ∧
  WaitAt T t i (st+1) ((inB (T.bt c) es' (List.range rd) ((es.getD j default).v.toNat % 2 ^ T.bt c)).map fun k => if st % 2=0 then (j,k) else (k,j)) ∧
  Ret s t [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31]
   [(T.F+112,T.F+120),(T.F+136,T.F+144),(T.eb c,T.eb c+24*es.length),(T.lb c,T.lb c+8*2 ^ T.bt c),(Tab.sa i+8,Tab.sa i+32)]
end
def inResidue (m : Nat) (es : List PEnt) (L : List Nat) (x : Nat) : List Nat :=
 L.filter fun j => (es.getD j default).v.toNat % m == x
theorem inResidue_one (es : List PEnt) (L : List Nat) : inResidue 1 es L 0=L:=by
 simp [inResidue,Nat.mod_one]
theorem inResidue_append {m rd x : Nat} {es : List PEnt} {e : PEnt} (h : rd≤es.length) :
  inResidue m (es ++ [e]) (List.range rd) x=inResidue m es (List.range rd) x:=by
 apply List.filter_congr
 intro i hi
 rw [List.mem_range] at hi
 simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (hi.trans_le h)]
theorem newP_eq (bt : Nat) (X Y : List PEnt) (st : Nat) (h : st / 2 < (if st % 2=0 then X else Y).length) :
   newP bt X Y st=(inResidue bt (if st % 2=0 then Y else X) (List.range (if st % 2=0 then min (st / 2) Y.length else min (st / 2+1) X.length))
    (((if st % 2=0 then X else Y).getD (st / 2) default).v.toNat % bt)).map fun k => if st % 2=0 then (st / 2,k) else (k,st / 2):=by
 unfold newP inResidue agree
 by_cases c : st % 2=0
 · simp only [if_pos c] at h ⊢
   rw [List.getElem?_eq_getElem h]
   simp only [List.getD_eq_getElem _ _ h]
   congr 1
   exact List.filter_congr fun k _ => by rw [Bool.beq_comm]
 · simp only [if_neg c] at h ⊢
   rw [List.getElem?_eq_getElem h]
   simp only [List.getD_eq_getElem _ _ h]
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrCall
section E1SrChain
namespace ShrincsGolfCandidate.S2769.Machine.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
variable {image : Image} {b : Word} {T : Tab}
shrincs_block kdS:=symRun {} (CODE_ms_kids.take 14) 0x1000#64 14
shrincs_block pr1:=symRun {} (CODE_ms_pair.take 6) 0x1000#64 9
shrincs_block pr2:=symRun {} ((CODE_ms_pair.drop 6).take 3) 0x1000#64 3
shrincs_block nx1:=symRun {noAlias:=true} (CODE_ms_next_pair.take 4) 0x1000#64 4
shrincs_block nx2:=symRun {} ((CODE_ms_next_pair.drop 5).take 4) 0x1000#64 9
shrincs_block nx3:=symRun {} ((CODE_ms_next_pair.drop 9).take 1) 0x1000#64 1
shrincs_block nx4:=symRun {} ((CODE_ms_next_pair.drop 10).take 4) 0x1000#64 4
def residueCode : List (BitVec 32):=[
 0x0266f6b3#32,0x02677733#32,0x02770733#32,0x00d70733#32,0x02677733#32]
shrincs_block residueBlock:=symRun {} residueCode 0x1000#64 5
theorem residue_eq (v : Node) (d k : Word) (hd : 0 < d.toNat) (hu : d.toNat≤2^20)
    (hk : k.toNat=2^64 % d.toNat) (hv : InMerkle v∨d.toNat=1) :
    (rv64_remu (rv64_remu (nodeLo1 v) d*k+rv64_remu (nodeLo0 v) d) d).toNat =
      v.toNat % d.toNat:=by
  have hn : d≠0#64:=by intro e;rw [e] at hd;contradiction
  rw [rv64_remu_toNat _ _ hn,BitVec.toNat_add,BitVec.toNat_mul,
    rv64_remu_toNat _ _ hn,rv64_remu_toNat _ _ hn,hk]
  rcases hv with hv | hv
  · have hm:=Nat.mul_le_mul (Nat.mod_lt (nodeLo1 v).toNat hd).le (Nat.mod_lt (2^64) hd).le
    have hh:=Nat.mul_le_mul hu hu
    have hl:=Nat.mod_lt (nodeLo0 v).toNat hd
    rw [Nat.mod_eq_of_lt (show (nodeLo1 v).toNat % d.toNat*(2^64 % d.toNat) < 2^64 by omega),
      Nat.mod_eq_of_lt (show (nodeLo1 v).toNat % d.toNat*(2^64 % d.toNat) +
        (nodeLo0 v).toNat % d.toNat < 2^64 by omega),Nat.add_mod_mod,
      ← Nat.mod_add_mod,← Nat.mul_mod,Nat.mod_add_mod]
    have he : (nodeLo1 v).toNat*2^64+(nodeLo0 v).toNat=v.toNat:=by
      unfold InMerkle MERKLE_RADIX HI_A at hv
      simp only [nodeLo0,nodeLo1,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
      omega
    rw [he]
  · simp [hv,Nat.mod_one]
theorem residue_run {im : Image} {pc : Word} (hc : HJ im pc residueCode)
  (s : F7) (hp : s.pc=pc) (v : Node) (m : Nat) (hm : 0 < m) (hu : m≤2^20)
  (hv : InMerkle v∨m=1)
  (lo : s.getReg .x13=nodeLo0 v) (hi : s.getReg .x14=nodeLo1 v)
  (hd : (s.getReg .x6).toNat=m) (hk : (s.getReg .x7).toNat=2^64 % m) :
  ∃ t,Steps im s 5 17 t∧t.pc=pc+20∧(t.getReg .x14).toNat=v.toNat % m ∧
   RegsPreserved [.x13,.x14] s t ∧ ∀ a,t.getMem a=s.getMem a:=by
 refine ⟨_,symRun_reloc residueBlock (by decide) hc s hp trivial,bv_reloc_pc0 pc 20,
  ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
 change (rv64_remu (rv64_remu (s.getReg .x14) (s.getReg .x6)*s.getReg .x7 +
  rv64_remu (s.getReg .x13) (s.getReg .x6)) (s.getReg .x6)).toNat=_
 rw [lo,hi]
 subst m
 exact residue_eq _ _ _ hm hu hk hv
theorem t24 (x : Nat) : (ED x <<< 1+ED x) <<< 3=ED (24*x):=by
 apply BitVec.eq_of_toNat_eq
 simp only [BitVec.toNat_shiftLeft,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
theorem qKb (x : Nat) : ED x <<< 1=ED (2*x):=by
 apply BitVec.eq_of_toNat_eq
 simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq];omega
theorem and1 (x : Nat) : ED x &&& 1#64=ED (x % 2):=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_and,show (1#64 : Word).toNat=1 from rfl,Nat.and_one_is_mod,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
theorem fld32 (w : Word) : (w <<< 16) >>> 48=ED (w.toNat / 2 ^ 32 % 2 ^ 16):=by
 apply BitVec.eq_of_toNat_eq
 have:=w.isLt
 simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow];omega
theorem dec1 (x : Nat) : ED (x+1)+18446744073709551615#64=ED x:=by
 rw [← ad8 x 1,BitVec.add_assoc,show (BitVec.ofNat 64 1+18446744073709551615#64 : Word)=0#64 by decide,BitVec.add_zero]
def Eqr (s t : F7) (x y : Nat) : Prop := ∀ a,x≤a→a < y→t.getMem (ED a)=s.getMem (ED a)
theorem Eqr.of_out {s t : F7} {rs : List (Nat × Nat)} {x y : Nat} (h : MemEqOutside rs s t) (hy : y≤MEMORY_BYTES) (hd : ∀ r ∈ rs,y≤r.1∨r.2≤x) : Eqr s t x y:=fun a h1 h2 =>
 h _ fun r hr => by rw [tn (by omega)];have:=hd r hr;omega
theorem fld_congr {s t : F7} {eb n k f : Nat} (h : Eqr s t eb (eb+24*n)) (hk : k < n) : fld f t eb k=fld f s eb k:=by
 unfold fld lw;rw [h _ (by omega) (by omega)]
theorem EntAt.congr {s t : F7} {eb n k : Nat} {e : PEnt} (h : Eqr s t eb (eb+24*n)) (hk : k < n) (he : EntAt s eb k e) : EntAt t eb k e:=by
 unfold EntAt Val lw at *
 rw [h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega)];exact he
theorem EntsAt.congr {s t : F7} {eb : Nat} {es : List PEnt} (h : Eqr s t eb (eb+24*es.length)) (he : EntsAt s eb es) : EntsAt t eb es:=fun j hj => (he j hj).congr h hj
theorem Chain.congr {f : Nat} {s t : F7} {eb : Nat} : ∀ {l : List Nat},(∀ k ∈ l,fld f t eb k=fld f s eb k)→Chain f s eb l→Chain f t eb l
 | [],_,_ => trivial
 | _ :: _,h,hc => ⟨(h _ List.mem_cons_self).trans hc.1,Chain.congr (fun k hk => h k (List.mem_cons_of_mem _ hk)) hc.2⟩
theorem Bkts.congr {f : Nat} {s t : F7} {a eb bt n : Nat} {es : List PEnt} {L : List Nat} (h : Eqr s t eb (eb+24*n)) (h' : Eqr s t a (a+8*2 ^ bt)) (hL : ∀ k ∈ L,k < n)
  (hB : Bkts f s a eb bt es L) : Bkts f t a eb bt es L:=fun x hx =>
 ⟨(h' _ (by omega) (by omega)).trans (hB x hx).1,(hB x hx).2.congr fun k hk => fld_congr h (hL k (List.mem_filter.mp hk).1)⟩
theorem NodeL.congr {s t : F7} {i rd : Nat} {es : List PEnt} (h : NodeL T s i rd es) (h0 : t.getMem (ED (Tab.sa i))=s.getMem (ED (Tab.sa i)))
    (h1 : Eqr s t (T.eb i) (T.eb i+24*es.length)) (h2 : Eqr s t (T.lb i) (T.lb i+8*2 ^ T.bt i)) : NodeL T t i rd es :=
  ⟨h0.trans h.cnt,h.room,h.le,h.ents.congr h1,fun j hj hr => (fld_congr h1 hj).trans (h.nx j hj hr),fun j hj => by rw [fld_congr h1 hj];exact h.us j hj,
    h.bk.congr h1 h2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) h.le⟩
theorem log2_half {c : Nat} (h : 2≤c) : c.log2=(c / 2).log2+1:=by rw [Nat.log2_def,if_pos h]
theorem kidNd {i : Nat} (h1 : 1≤ i) (h2 : i < T.tip0) (k : Nat) (hk : k < 2) : T.Nd (2*i+k):=⟨by omega,by omega⟩
theorem qJ3 {i k : Nat} (h1 : 1≤ i) (hk : k < 2) : T.row (2*i+k)=T.row i+64:=by
 unfold Tab.row;rw [log2_half (by omega : 2≤2*i+k),show (2*i+k) / 2=i by omega];ring
theorem qJ1 (hc : SrShared image b) (h : TabOK T) {s : F7} {i x y : Nat} (hpc : s.pc=ad b 366) (h1 : 1≤ i) (h2 : i < T.tip0)
   (w0 : s.getMem (ED (T.row (2*i+0)+8*0))=T.w (2*i+0).log2 0) (w1 : s.getMem (ED (T.row (2*i+0)+8*1))=T.w (2*i+0).log2 1)
   (hA : AtN T s i) (r10 : s.getReg .x10=ED x) (r11 : s.getReg .x11=ED y) :
   ∃ t,Run image s t 18∧t.getReg .x10=ED (T.eb (2*i)+24*x)∧t.getReg .x11=ED (T.eb (2*i+1)+24*y) ∧
    t.pc=s.getReg .x1 &&& ~~~1#64∧RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a,t.getMem a=s.getMem a:=by
 have hN:=kidNd h1 h2 0 (by omega)
 have hN':=kidNd h1 h2 1 (by omega)
 have v0:=rowOk h hN (k:=0) (by omega)
 have v1:=rowOk h hN (k:=1) (by omega)
 rw [qJ3 h1 (by omega),show T.row i+64+8*0=T.row i+64 by omega,← ad8,← hA.2] at v0 w0
 rw [qJ3 h1 (by omega),show T.row i+64+8*1=T.row i+72 by omega,← ad8,← hA.2] at v1 w1
 have r:=symRun_reloc kdS rfl (CodeAt.sub hc.kids 0 14 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
   (by simp only [Result.obligs,kdS.res,Oblig.all,Oblig.holds,Addr.eval,E.eval];exact ⟨v0,v1⟩)
 have p : kdS.res.pc.eval s+(ad b 366+BitVec.ofNat 64 (4*0) - 0x1000#64)=ad (ad b 366) 14:=by dsimp only [kdS.res,E.eval];exact bv_reloc_off _ _ _ _ rfl
 have el : (2*i+1).log2=(2*i+0).log2:=by rw [log2_half (by omega),log2_half (by omega : 2≤2*i+0)];congr 2;omega
 have b0:=(h.eb _ hN).1
 have b1:=(h.eb _ hN').1
 rw [el] at b1
 have o1 : ED (2*i+1)=ED (2*i)+1#64:=(ad8 _ 1).symm
 rw [Nat.add_zero] at b0 w0 w1 b1
 refine ⟨_,⟨15,18,by omega,le_rfl,r.trans (Steps.of_ret hc.kids 14 rfl _ p)⟩, ?_, ?_,rfl,SymState.regsPreserved (clob:=[.x6, .x10, .x11, .x28, .x29]) rfl s _,fun a => rfl⟩
 · change (s.getReg .x8 <<< 1*s.getMem (s.getReg .x9+72#64)+s.getMem (s.getReg .x9+64#64))+(s.getReg .x10 <<< 1+s.getReg .x10) <<< 3=_
   rw [w0,w1,hA.1,r10,t24,qKb,BitVec.mul_comm,b0,ad8]
 · change (s.getReg .x8 <<< 1*s.getMem (s.getReg .x9+72#64)+s.getMem (s.getReg .x9+64#64))+(s.getReg .x11 <<< 1+s.getReg .x11) <<< 3+s.getMem (s.getReg .x9+72#64)=_
   rw [w0,w1,hA.1,r11,t24,qKb,← ad8,← b1,o1,BitVec.mul_add,BitVec.mul_one,BitVec.mul_comm]
   ac_rfl
theorem qJ4 (hc : SrAt image b) (h : TabOK T) {s : F7} {i x y : Nat} (hpc : s.pc=ad b 366) (h1 : 1≤ i) (h2 : i < T.tip0)
  (w0 : s.getMem (ED (T.row (2*i+0)+8*0))=T.w (2*i+0).log2 0) (w1 : s.getMem (ED (T.row (2*i+0)+8*1))=T.w (2*i+0).log2 1)
  (hA : AtN T s i) (r10 : s.getReg .x10=ED x) (r11 : s.getReg .x11=ED y) :
  ∃ t,Run image s t 18∧t.getReg .x10=ED (T.eb (2*i)+24*x)∧t.getReg .x11=ED (T.eb (2*i+1)+24*y) ∧
   t.pc=s.getReg .x1 &&& ~~~1#64∧RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a,t.getMem a=s.getMem a :=
 qJ1 hc.toSrShared h hpc h1 h2 w0 w1 hA r10 r11
theorem Twin.append {es : List PEnt} {e : PEnt} {j : Nat} (hj : j < es.length) (h : Twin es j) : Twin (es ++ [e]) j:=by
 unfold Twin at *
 rw [List.getD_append _ _ _ _ hj,List.map_append,List.count_append];omega
theorem qKc {base : Word} {code : List (BitVec 32)} {s : F7} (h : s.pc=base) (_ : HJ image base code) : s.pc=ad base 0:=h.trans (BitVec.add_zero _).symm
theorem WaitAt.cons {s : F7} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h : WaitAt T s i st (p :: q)) :
    ∃ e j ps,p=(if st % 2=1 then (e,j) else (j,e))∧q=ps.map (fun j => if st % 2=1 then (e,j) else (j,e))∧s.getMem (ED (Tab.sa i+16))=ED e ∧
      s.getMem (ED (Tab.sa i+24))=ED (j+1)∧fld 32 s (T.eb (2*i+st % 2)) j=hd1 ps∧Chain 32 s (T.eb (2*i+st % 2)) ps:=by
  obtain ⟨e,ps,h1,h2,h3,h4⟩:=h
  cases ps with
  | nil => simp at h1
  | cons j ps =>
    rw [List.map_cons,List.cons.injEq] at h1
    exact ⟨e,j,ps,h1.1,h1.2,h2,h3,h4.1,h4.2⟩
theorem qKa (st : Nat) : (ED (st % 2) != 0#64)=true↔st % 2=1:=by
 rcases Nat.mod_two_eq_zero_or_one st with h | h <;> rw [h] <;> decide
theorem next_spec (hc : SrAt image b) (h : TabOK T) : qJ7 image b T:=by
 intro s i st p q hpc hE h1 h2 hA r24 c1 hW hq r10 r11
 have hM : MEMORY_BYTES=2 ^ 24:=rfl
 have t2:=h.tip0.2
 have hs : Tab.sa i=0x110000+32*i:=rfl
 obtain ⟨F8,F0,F1⟩:=h.F
 have hN:=kidNd h1 h2 0 (by omega)
 have hN':=kidNd h1 h2 1 (by omega)
 rw [Nat.add_zero] at hN
 have hb:=h.eb _ hN
 have hb':=h.eb _ hN'
 have c2:=(h.cap _ hN).2.2
 have c2':=(h.cap _ hN').2.2
 obtain ⟨hp1,hp2⟩:=hq p List.mem_cons_self
 obtain ⟨e,j,ps,hp,hq',w16,w24,fj,cj⟩:=hW.cons
 obtain ⟨s1,t1,m1⟩ : ∃ u,Stp image (ad b 583) 4 4 [.x6] s u ∧ ∀ a,u.getMem a=if a=ED (T.F+128) then ED (p.1+2 ^ 16*p.2) else
     if a=ED (T.F+136) then s.getReg .x1 else s.getMem a:=by
   have v1 : Ok (s.getReg .x2+128#64):=by rw [hE.sp,ad8];exact ok (by omega) (by omega)
   have v2 : Ok (s.getReg .x2+136#64):=by rw [hE.sp,ad8];exact ok (by omega) (by omega)
   refine ⟨_,⟨symRun_reloc nx1 rfl (CodeAt.sub hc.next 0 4 (by decide)) s (qKc hpc hc.next)
     (by simp only [Result.obligs,nx1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval];exact ⟨v1,v2⟩),by rw [SymState.toState_pc];dsimp only [nx1.res,E.eval];exact bv_reloc_off _ _ _ _ rfl,
     SymState.regsPreserved rfl s _⟩,fun a => ?_⟩
   have eo : s.getReg .x10 ||| s.getReg .x11 <<< 16=ED (p.1+2 ^ 16*p.2):=by
     rw [r10,r11]
     apply BitVec.eq_of_toNat_eq
     rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
       Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt (by omega : p.1 < 2 ^ 16)];omega
   rw [← eo,← ad8 T.F 128,← ad8 T.F 136,← hE.sp]
   simp only [SymState.toState_getMem,nx1.res,memEval,Addr.eval,E.eval,BinOp.eval,show (16#64 : Word).toNat % 64=16 from rfl];rfl
 have o1 : MemEqOutside [(T.F+128,T.F+144)] s s1:=fun a ha => by
   have:=ha _ List.mem_cons_self
   dsimp only at this
   rw [m1,if_neg,if_neg] <;> rintro rfl <;> rw [tn (by omega)] at this <;> omega
 obtain ⟨s2,t2',q2,ra2,g2,m2⟩:=qJ8 (i:=4) hc.next rfl rfl s1 t1.pc
 have q2' : s2.pc=ad b 366:=by rw [q2];unfold ad;rw [BitVec.add_assoc,BitVec.add_assoc];rfl
 have k2 : ∀ r ∉ [Reg.x1, .x6],s2.getReg r=s.getReg r:=fun r hr => by
   simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
   exact (g2 r (by simp [hr])).trans (t1.regs r (by simp [hr]))
 have om : ∀ a,(∀ x ∈ [(T.F+128,T.F+144)],a.toNat < x.1∨x.2≤a.toNat)→s2.getMem a=s.getMem a:=fun a ha => (m2 a).trans (o1 a ha)
 have tabW : ∀ k < 8,s2.getMem (ED (T.row (2*i+0)+8*k))=T.w (2*i+0).log2 k:=fun k hk => by
   have h0:=log2_lt h (kidNd h1 h2 0 (by omega))
   have h2:=h.tb
   have h3:=(h.tbo (T.row (2*i+0)+8*k) (by unfold Tab.row;omega) (by unfold Tab.row;omega)).1
   unfold Scr at h3
   rw [om _ (fun x hx => by rw [List.mem_singleton.mp hx,tn (by unfold Tab.row;omega)];dsimp only;omega)]
   exact hE.tab _ h0 k hk
 obtain ⟨s3,⟨n3,k3,hn3,hk3,t3⟩,x10,x11,q3,g3,m3⟩:=qJ4 hc h q2' h1 h2 (tabW 0 (by omega)) (tabW 1 (by omega)) ⟨(k2 _ (by decide)).trans hA.1,(k2 _ (by decide)).trans hA.2⟩
   ((k2 _ (by decide)).trans r10) ((k2 _ (by decide)).trans r11)
 rw [ra2,adEven hc.next] at q3
 have o3 : MemEqOutside [(T.F+128,T.F+144)] s s3:=fun a ha => (m3 a).trans (om a ha)
 have k3' : ∀ r ∉ [Reg.x1, .x6, .x10, .x11, .x28, .x29],s3.getReg r=s.getReg r:=fun r hr => by
   simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
   exact (g3 r (by simp [hr])).trans (k2 r (by simp [hr]))
 have x24:=(k3' .x24 (by decide)).trans r24
 have c3 : s3.getMem (s3.getReg .x24+8#64)=ED st:=by
   rw [x24,ad8,o3 _ (fun x hx => by rw [List.mem_singleton.mp hx,tn (by omega)];dsimp only;omega)];exact c1
 have v8 : Ok (s3.getReg .x24+8#64):=by rw [x24,ad8];exact ok (by omega) (by omega)
 have hj : j < T.room (2*i+st % 2):=by
   rcases Nat.mod_two_eq_zero_or_one st with c | c <;> rw [c] at hp ⊢ <;> simp at hp <;> rw [hp] at hp1 hp2
   · exact hp1
   · exact hp2
 have hbj:=h.eb _ (kidNd h1 h2 (st % 2) (Nat.mod_lt _ (by omega)))
 obtain ⟨s4,n4,hn4,t4,x6,m4⟩ : ∃ u n,n≤5∧Stp image (ad b 583) n 10 [.x5, .x6] s3 u∧u.getReg .x6=ED (T.eb (2*i+st % 2)+24*j) ∧ ∀ a,u.getMem a=s3.getMem a:=by
   obtain ⟨u,hu,u6,mu⟩ : ∃ u,Stp image (ad b 583) 4 (if st % 2=1 then 10 else 9) [.x5, .x6] s3 u∧u.getReg .x6=s3.getReg .x11 ∧ ∀ a,u.getMem a=s3.getMem a:=by
     refine ⟨_,⟨symRun_reloc nx2 rfl (CodeAt.sub hc.next 5 4 (by decide)) s3 q3 (by simp only [Result.obligs,nx2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval];exact v8), ?_,
       SymState.regsPreserved rfl s3 _⟩,rfl,fun a => rfl⟩
     rw [SymState.toState_pc];dsimp only [nx2.res,E.eval]
     exact pcT (c:=CmpOp.ne.eval (s3.getMem (s3.getReg .x24+8#64) &&& 1#64) 0#64) (by rw [c3,and1];exact qKa st) rfl rfl
   by_cases c : st % 2=1
   · rw [if_pos c] at hu hp
     exact ⟨u,4,by omega,hu,by rw [u6,x11,hp,c],mu⟩
   · rw [if_neg c] at hu hp
     obtain ⟨w,hw,w6,mw⟩ : ∃ w,Stp image (ad b 583) 1 10 [.x6] u w∧w.getReg .x6=u.getReg .x10 ∧ ∀ a,w.getMem a=u.getMem a :=
       ⟨_,⟨symRun_reloc nx3 rfl (CodeAt.sub hc.next 9 1 (by decide)) u hu.pc (by trivial),by rw [SymState.toState_pc];dsimp only [nx3.res,E.eval];exact bv_reloc_off _ _ _ _ rfl,
        SymState.regsPreserved rfl u _⟩,rfl,fun a => rfl⟩
     exact ⟨w,5,le_rfl,hu.trans hw [.x5, .x6],by rw [w6,hu.keep .x10,x10,hp,show st % 2=0 by omega];rfl,fun a => (mw a).trans (mu a)⟩
 have hlw : s4.getMem (s4.getReg .x6+16#64)=s.getMem (ED (T.eb (2*i+st % 2)+24*j+16)):=by
   rw [x6,ad8,m4,o3 _ (fun x hx => by rw [List.mem_singleton.mp hx,tn (by omega)];dsimp only;omega)]
 have y24:=(t4.keep .x24).trans x24
 obtain ⟨s5,t5,m5⟩ : ∃ u,Stp image (ad b 583) 4 14 [.x6] s4 u ∧ ∀ a,u.getMem a=if a=ED (Tab.sa i+24) then ED (hd1 ps) else s4.getMem a:=by
   have v1 : Ok (s4.getReg .x24+24#64):=by rw [y24,ad8];exact ok (by omega) (by omega)
   have v2 : Ok (s4.getReg .x6+16#64):=by rw [x6,ad8];exact ok (by omega) (by omega)
   refine ⟨_,⟨symRun_reloc nx4 rfl (CodeAt.sub hc.next 10 4 (by decide)) s4 t4.pc (by simp only [Result.obligs,nx4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval];exact ⟨v1,v2⟩),
     by rw [SymState.toState_pc];dsimp only [nx4.res,E.eval];exact bv_reloc_off _ _ _ _ rfl,SymState.regsPreserved rfl s4 _⟩,fun a => ?_⟩
   have ev : (s4.getMem (s4.getReg .x6+16#64) <<< 16) >>> 48=BitVec.ofNat 64 (hd1 ps):=by rw [hlw,fld32,← fj];rfl
   rw [← ev,← ad8 (Tab.sa i) 24,← y24]
   simp only [SymState.toState_getMem,nx4.res,memEval,Addr.eval,E.eval,BinOp.eval,show (16#64 : Word).toNat % 64=16 from rfl,show (48#64 : Word).toNat % 64=48 from rfl]
 obtain ⟨s6,t6,q6,ra6,g6,m6⟩:=qJ8 (i:=14) hc.next rfl rfl s5 t5.pc
 have q6' : s6.pc=ad b 381:=by rw [q6];unfold ad;rw [BitVec.add_assoc,BitVec.add_assoc];rfl
 have k6 : ∀ r ∉ [Reg.x1, .x5, .x6],s6.getReg r=s3.getReg r:=fun r hr => by
   simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
   exact (g6 r (by simp [hr])).trans ((t5.regs r (by simp [hr])).trans (t4.regs r (by simp [hr])))
 have far : ∀ a,a≤MEMORY_BYTES→a≠Tab.sa i+24→s6.getMem (ED a)=s3.getMem (ED a):=fun a ha hne => by
   rw [m6,m5,if_neg (ne' ha (by omega) hne),m4]
 have low : ∀ a,a < T.F+128→a≠Tab.sa i+24→s6.getMem (ED a)=s.getMem (ED a):=fun a ha hne => by
   rw [far a (by omega) hne,o3 _ (fun x hx => by rw [List.mem_singleton.mp hx,tn (by omega)];exact Or.inl ha)]
 refine ⟨s6,⟨_,_, ?_, ?_,((((t1.run.trans t2').trans t3).trans t4.run).trans t5.run).trans t6⟩,q6',by rw [ra6,adAdd],(k6 _ (by decide)).trans x10,(k6 _ (by decide)).trans x11, ?_, ?_, ?_,
   fun r hr => ?_,fun a ha => ?_⟩
 · omega
 · omega
 · refine ⟨e,ps,hq',by rw [low _ (by omega) (by omega)];exact w16,by rw [m6,m5,if_pos rfl],cj.congr fun k hk => ?_⟩
   have hk' : k < T.room (2*i+st % 2):=by
     have:=hq (if st % 2=1 then (e,k) else (k,e)) (List.mem_cons_of_mem _ (by rw [hq'];exact List.mem_map.mpr ⟨k,hk,rfl⟩))
     rcases Nat.mod_two_eq_zero_or_one st with c | c <;> rw [c] at this ⊢ <;> simp at this
     · exact this.1
     · exact this.2
   unfold fld lw;rw [low _ (by omega) (by omega)]
 · rw [far _ (by omega) (by omega),m3,m2,m1,if_pos rfl]
 · rw [far _ (by omega) (by omega),m3,m2,m1,if_neg (ne' (by omega) (by omega) (by omega)),if_pos rfl]
 · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
   exact (k6 r (by simp [hr])).trans (k3' r (by simp [hr]))
 · have a1:=ha _ List.mem_cons_self
   have a2:=ha (Tab.sa i+24,Tab.sa i+32) (by simp)
   dsimp only at a1 a2
   rw [m6,m5,if_neg,m4,o3 a (fun x hx => by rw [List.mem_singleton.mp hx];exact a1)]
   rintro rfl;rw [tn (by omega)] at a2;omega
end ShrincsGolfCandidate.S2769.Machine.Sr
end E1SrChain
