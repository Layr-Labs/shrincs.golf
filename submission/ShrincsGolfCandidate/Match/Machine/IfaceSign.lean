import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.Machine.NttDispatch
import ShrincsGolfCandidate.Match.Machine.StrideRun
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudSearch
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.SearchUP
local notation "ED"=>BitVec.ofNat 64
local notation "F7"=>RiscvZkvm.Rv64.MachineState
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def StackMS (s : F7) (n : Nat) : Prop :=
 (s.getReg .x2).toNat % 8=0∧MS_TAB_END+n≤(s.getReg .x2).toNat∧(s.getReg .x2).toNat≤MEMORY_BYTES
theorem StackMS.ok {s : MachineState} {n : Nat} (h : StackMS s n) : StackOK s n:=⟨h.1,by have:=h.2.1;simp only [MS_TAB_END] at this;omega,h.2.2⟩
def msOffset (k : Nat) : Nat:=if k=2 then 480 else if k=6 then 168 else 80*k
def msCount (k : Nat) : Nat:=if k=1 then 88 else if k=6 then 72 else 80
def MsTabAt (s : F7) (a : Word) (k : Nat) : Prop :=
 ∀ i < msCount k,s.getMem (a+ED (8*i))=msWords.getD (msOffset k+i) 0
def Fit : Tr→VT→Prop
 | .tip r, .low v n _ => InMerkle v∧n < r
 | .join _ _ a b, .up v x y _ => InMerkle v∧Fit a x∧Fit b y
 | _,_ => False
def FitPair : Tr→VT × VT→Prop
 | .join _ _ a b,p => Fit a p.1∧Fit b p.2
 | _,_ => False
def VTAt (s : F7) (heap : Word) : VT→Nat→Prop
 | .low v n _,i => NodeAt s (heap+ED (32*i)) v∧s.getMem (heap+ED (32*i+24))=ED n
 | .up v x y _,i => NodeAt s (heap+ED (32*i)) v∧VTAt s heap x (2*i)∧VTAt s heap y (2*i+1)
structure PairAt (s : F7) (heap : Word) (t : Tr) (p : VT × VT) : Prop where
 fit : FitPair t p
 left : VTAt s heap p.1 2
 right : VTAt s heap p.2 3
structure EndsAt (s : F7) (l : Nat) (nds : List (List Node)) : Prop where
 len : nds.length=htN l
 size : ∀ lf < htN l,(nds.getD lf []).length=3
 lt : ∀ lf < htN l, ∀ x ∈ nds.getD lf [],InChain x
 mem : ∀ lf < htN l, ∀ j < 3,NodeAt s (ED (0x70000+96*lf+32*j))
  ((nds.getD lf []).getD j 0)
def qcT : Nat→Nat | 0 => 0 | 1 => 1134 | 2 => 2080 | _ => 3214
def activeBase (l : Nat) : Nat:=0x620000+32*qcT l
structure ActiveAt (s : F7) (l : Nat) (a : Active) : Prop where
 len : a.length=htL l
 size : ∀ c < htL l,(a.getD c []).length=htW l
 mem : ∀ c < htL l, ∀ j < htW l,NodeAt s (ED
  (activeBase l+32*(c*htW l+j))) ((a.getD c []).getD j 0)
structure TopTreeAt (s : F7) (t3 : Scheme.Top) : Prop where
 pair : PairAt s ADDR_L3_HEAP (htShape 3) t3.pair
def tip0 (k : Nat) : Nat:=if k < 4 then htN k else 4*2 ^ k
def qcQ : Prop := ∀ k < 7,msWords.getD (msOffset k) 0=ED (tip0 k) ∧
 msWords.getD (msOffset k+3) 0=(if k=3 then 0#64 else 1#64)
theorem headers : qcQ:=by unfold qcQ;decide +kernel
abbrev RETRY_END : Nat:=0x610000
theorem staging_room :
 (∀ l < 4,0x70000+96*htN l≤0x87400∧64*tip0 l≤0x10000) ∧
 64*tip0 3≤0x8000 ∧
 (∀ l < 3,activeBase l+32*htL l*htW l=activeBase (l+1)) ∧
 activeBase 3≤0x640000∧RETRY_END+16*126≤0x611000 ∧
 0x611000+16*2048≤activeBase 0∧0x640000+32*27392≤0x730000 ∧
 (∀ u < 7,4≤u→64*tip0 u≤0x10000) ∧
 0x800000+(REJ_CAP+1)*0x21000≤0xde0000:=by decide +kernel
def qcU : Nat→Nat | 0 => 37041144 | 1 => 38446361 | 2 => 37724995 | 3 => 68491631 | _ => 28617537
def PC : Nat:=100
inductive MsCase : Ctx→Tr→Nat→Nat→Nat→Prop
 | ht (l tree : Nat) (nds : List (List Node)) (hl : l < 4) (ht : tree < 2 ^ 64) : MsCase (htCtx l tree nds) (htShape l) (htHeight l) l tree
 | fts (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) (u : Nat) (h4 : 4≤u) (h6 : u≤6) (hp : pos < 2 ^ 40) : MsCase (ftsCtx pos tops ds) (ftsShape u) (u+3) u pos
abbrev qcR : Nat:=0x4900
def ubA (i : Nat) : Word:=ED (qcR+i)
structure UBAt (s : F7) (l tr lf cr : Nat) (m : Word) : Prop where
 hdr : s.getMem (ubA 0)=ED (4+(l+1)*2 ^ 8+lf*2 ^ 12)
 tree : s.getMem (ubA 8)=ED tr
 z0 : s.getMem (ubA 48)=0#64
 z1 : s.getMem (ubA 56)=0#64
 carry : s.getMem (ubA 96)=ED cr
 row : s.getMem (ubA 104)=m
 offers : s.getMem (ubA 112)=ED (mTop l)
 refused : s.getMem (ubA 120)=ED SKIP_K
 state : s.getMem (ubA 144)=0#64
structure UpAt (s : F7) (l : Nat) (m : Word) : Prop where
 row : MetaAt s m (l+1)
 al : m.toNat % 8=0
 lo : (s.getReg .x2).toNat≤m.toNat
 hi : m.toNat+128≤MEMORY_BYTES
 dp : DpInMem s (dpA (l+1)) (htW (l+1)) (htV (l+1))
def qcV : List (Nat × Nat):=[(0x1000,0x1060),(0x1260,0x1310),(qcR,qcR+0xb8)]
def MsUSpec : Prop :=
 ∀ (s : F7) (l tree tr lf cr : Nat) (nds : List (List Node)) (m tab heap : Word),s.pc=SG_PC_ms_search→l < 3→tree < 2 ^ 64→tr < 2 ^ 64→lf < htN (l+1) →
  cr < htCarryT (l+1)→UBAt s l tr lf cr m→UpAt s l m →
  MsTabAt s tab l→tab.toNat % 8=0→(s.getReg .x2).toNat≤tab.toNat→tab.toNat+8*msCount l≤MEMORY_BYTES →
  heap=ADDR_HT_HEAP→EndsAt s l nds →
  StackMS s 192→s.getReg .x10=tab→s.getReg .x11=heap→s.getReg .x12=ED tree →
  SimRun signImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l+1) tr lf) (accU (skipOK (l+1)) (l+1) cr) (htShape l) (htHeight l))
   (qcU l+PC*mTop l+(mTop l+(htShape l).lazyHard (fun _ => 1) (htHeight l))) (fun u r cst =>
   Ret s u callerClob (qcV ++ [(heap.toNat+64,heap.toNat+64*tip0 l),(MS_STATE,RETRY_END),stk s 192]) ∧
   Cost cst (qcU l+PC*mTop l) (mTop l+(htShape l).lazyHard (fun _ => 1) (htHeight l)) ∧
   match r with
   | none => u.getReg .x10=0#64
   | some (p,a) => u.getReg .x10=1#64∧PairAt u heap (htShape l) p∧WDigs u ((decodeHWotsTarget (l+1) cr a).getD []) (htL (l+1)))
structure UBFAt (s : F7) (tr lf cr : Nat) (m : Word) : Prop where
 hdr : s.getMem (ubA 0)=ED (4+lf*2 ^ 12)
 tree : s.getMem (ubA 8)=ED tr
 z0 : s.getMem (ubA 48)=0#64
 z1 : s.getMem (ubA 56)=0#64
 carry : s.getMem (ubA 96)=ED cr
 row : s.getMem (ubA 104)=m
 offers : s.getMem (ubA 112)=ED (mTop 4)
 refused : s.getMem (ubA 120)=ED SKIP_K
 state : s.getMem (ubA 144)=0#64
structure Up0At (s : F7) (m : Word) : Prop where
 row : MetaAt s m 0
 al : m.toNat % 8=0
 lo : (s.getReg .x2).toNat≤m.toNat
 hi : m.toNat+128≤MEMORY_BYTES
 dp : DpInMem s (dpA 0) (htW 0) (htV 0)
def FFit : Nat→Tr→VT→Prop
  | 0, .tip r, .low v n mid => InChain v∧n < r∧InChain mid
  | h+1, .join _ _ a b, .up v x y mid =>
    (if h≤1 then InChain v∧InChain mid else InMerkle v)∧FFit h a x∧FFit h b y
  | _,_,_ => False
def MidAt (s : F7) : VT→Nat→Nat→Prop
  | .low _ _ m,_,i => NodeAt s (ED (0x70000+32*i)) m
  | .up _ x y m,h,i => (h≤2→NodeAt s (ED (0x70000+32*i)) m) ∧
      MidAt s x (h - 1) (2*i)∧MidAt s y (h - 1) (2*i+1)
structure PairFAt (s : F7) (heap : Word) (u : Nat) (p : VT × VT) : Prop where
  fit : match ftsShape u with
    | .join _ _ a b => FFit (u+2) a p.1∧FFit (u+2) b p.2
    | _ => False
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3
  mids : MidAt s p.1 (u+2) 2∧MidAt s p.2 (u+2) 3
def fCost (u : Nat) : Nat:=mTop 4+(ftsShape u).lazyHard ftsWeight (u+3)
def SFit.stack (s : F7) (n : Nat) : Prop :=
 (s.getReg .x2).toNat % 16=0∧0xf9fec0+n≤(s.getReg .x2).toNat ∧
  (s.getReg .x2).toNat≤0xfa0000
def NonceAt (s : F7) (t n : Nat) : Prop:=s.getMem (ADDR_SMALL_DIGS+ED (8*(4+t)))=ED n
structure FtsInMem (s : F7) (gd : GoodDigest) (f : FtsOut) : Prop where
 guard : NodeAt s (ED (slotA 0)) f.guard
 edges : ∀ i < 46,NodeAt s (ED (slotA (1+i))) (f.edges.getD i 0)
 path : ∀ k < gd.pos.uLog,NodeAt s (ED (mnodeA k)) (f.path.getD k 0)
 nonce : NonceAt s 4 f.nonce
def SG_D : Nat:=32*(2047*125)+64*2048+10000
structure LayerInMem (s : F7) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
 ctr : s.getMem (ADDR_CTRS+ED (8*l))=ED o.ctr
 nonce : NonceAt s l o.nonce
 rem : W2At s (ADDR_CARRY+ED (16*(l+1))) (auth0Strip l (o.path.getD 0 0)).1
 chains : ∀ c < htL l,NodeAt s (ED (slotA (1+htChainOff l+c))) (o.chains.getD c 0)
 path : ∀ j < pathLen l (p.leafAt l) - 1,NodeAt s (ED (mnodeA (laySlot p l+j))) (o.path.getD (j+1) 0)
structure PackMem (s : F7) (p : ParsedSig) (nds : List Node) : Prop where
 r0 : s.getMem ADDR_R97=p.r.extractLsb' 0 64
 r1 : s.getMem (ADDR_R97+8#64)=(p.r.extractLsb' 64 SALT_HI).setWidth 64
 ctr : ∀ l < 4,s.getMem (ADDR_CTRS+ED (8*l))=ED (if h : l < 4 then p.ctr ⟨l,h⟩ else 0)
 top : W2At s ADDR_CARRY p.authTopRem
 carried : ∀ l < 4,W2At s (ADDR_CARRY+ED (16*(l+1))) (p.carried l)
 chains : ∀ i < 133,NodeAt s (ED (slotA i)) (p.chainLike i)
 nonce : ∀ t < 5,NonceAt s t (p.non t)
 nodes : ∀ j < 36,NodeAt s (ED (mnodeA j)) (nds.getD j 0)
def PackFields (p : ParsedSig) (gd : GoodDigest) (nds : List Node) : Prop :=
 (∀ j : Fin N_MERKLE,p.hi j=highOf gd.pos nds j.val)∧p.stream=streamOf gd.pos nds
theorem qcN (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat→LayerOut) :
  PackFields (mkSig r gd.pos f o) gd (sentNodes f o) :=
 ⟨fun _ => rfl,rfl⟩
def routeTab : List Nat:=[
 30244864,85196800,169984000,226820096,293666816,360775680,423755776,486801408,
 549978112,613416960,677380096,767852544,847253504,893517824,964755456,1027735552,
 1111711744,1153957888,1217396736,1281359872,1380294656,1434517504,1501626368,1564606464,
 1644412928,1690828800,1754267648,1818230784,1904541696,1988104192,2034368512,2105606144,
 18446744071583170560,18446744071662878720,18446744071709392896,18446744071772831744,0,30244864,289538048,85196800,
 169984000,226820096,360775680,427884544,490864640,553910272,617086976,680525824,
 811597824,767852544,914362368,964755456,1027735552,1111711744,1153957888,1217396736,
 1281359872,1380294656,1434517504,1501626368,1564606464,1644412928,1690828800,1754267648,
 1818230784,1904541696,1988104192,2034368512,2105606144,18446744071583170560,18446744071662878720,18446744071709392896,
 18446744071772831744,0,30244864,289538048,85196800,169984000,226820096,360775680,
 427884544,490864640,553910272,617086976,680525824,811597824,767852544,914362368,
 960626688,1031864320,1161953280,1111711744,1221066752,1284505600,1415577600,1380294656,
 1501626368,1568735232,1698824192,1644412928,1757937664,1821376512,1952448512,1904541696,
 2055213056,2105606144,18446744071583170560,18446744071662878720,18446744071709392896,18446744071772831744,0,30244864,
 289538048,356646912,85196800,169984000,226820096,427884544,494993408,557973504,
 621019136,684195840,814743552,878706688,767852544,981471232,1031864320,1161953280,
 1111711744,1221066752,1284505600,1415577600,1380294656,1501626368,1568735232,1698824192,
 1644412928,1757937664,1821376512,1952448512,1904541696,2055213056,2105606144,18446744071583170560,
 18446744071662878720,18446744071709392896,18446744071772831744,0]
theorem routeTab_length : routeTab.length=148:=rfl
def RouteTabAt (s : F7) : Prop :=
 ∀ i < 148,s.getMem (ED (0xfdf000+8*i))=ED (routeTab.getD i 0)
theorem RouteTabAt.keep {s t : F7} (h : RouteTabAt s)
  (m : ∀ a : Word,0xfdf000≤a.toNat→a.toNat < 0xfdf4a0→t.getMem a=s.getMem a) :
  RouteTabAt t:=fun i hi =>
 (m _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)
  (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).trans (h i hi)
theorem RouteTabAt.frame {s t : F7} {rs : List (Nat × Nat)} (h : RouteTabAt s)
  (m : MemEqOutside rs s t) (hr : ∀ r ∈ rs,r.2≤0xfdf000∨0xfdf4a0≤r.1) : RouteTabAt t :=
 h.keep fun a lo hi => m a fun r hr' => by
  rcases hr r hr' with h1 | h1
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)
def PackSpec (image : Image) (entry : Word) : Prop :=
 ∀ (s : F7) (p : ParsedSig) (nds : List Node) (gd : GoodDigest),
  s.pc=entry→Encodable p→(∀ x ∈ nds,InMerkle x)→PackFields p gd nds →
  Survive.RodataAt s→RouteTabAt s→PackMem s p nds→DigestInMem s gd→SFit.stack s 80 →
  ∃ t k cyc,k≤80000∧cyc≤80000∧Steps image s k cyc t ∧
   Ret s t callerClob [(80,80+S_BYTES),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
   readBuffer t 80 S_BYTES=encodeSig p
theorem PackSpec.mkSig_run {image : Image} {entry : Word} (h : PackSpec image entry)
  (s : F7) (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat→LayerOut)
  (pc : s.pc=entry) (ok : Encodable (mkSig r gd.pos f o))
  (valid : ∀ x ∈ sentNodes f o,InMerkle x) (ro : Survive.RodataAt s) (route : RouteTabAt s)
  (mem : PackMem s (mkSig r gd.pos f o) (sentNodes f o))
  (dig : DigestInMem s gd) (sp : SFit.stack s 80) :
  ∃ t k cyc,k≤80000∧cyc≤80000∧Steps image s k cyc t ∧
   Ret s t callerClob [(80,2834),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
   readBuffer t 80 2754=encodeSig (mkSig r gd.pos f o) :=
 h s _ _ gd pc ok valid (qcN r gd f o) ro route mem dig sp
def qcO : Nat:=mTop 2+mTop 1+mTop 0+mTop 4
def qcM : Nat:=SFit.once
def qcP : Nat:=SFit.attempt
theorem sg_prices : qcO=4808321∧SG_D=8329072∧qcM=270018965 ∧
  qcP=1957298062∧REJ_CAP+1=26∧M_FTS=46563389:=by
 repeat' constructor <;> decide
namespace SFit
theorem sg_room :
  once+(REJ_CAP+1)*attempt+M_FTS*trial+5918860909=CYCLE_LIMIT ∧
  once+(REJ_CAP+1)*attempt+M_FTS*trial < CYCLE_LIMIT :=
 ⟨envelope,sg_sum (n:=REJ_CAP+1) (m:=M_FTS) le_rfl (by decide)
  le_rfl le_rfl le_rfl⟩
end SFit
theorem sg_sum : qcM+(REJ_CAP+1)*qcP+M_FTS*SFit.trial < CYCLE_LIMIT :=
 SFit.sg_room.2
theorem sg_room :
  qcM+(REJ_CAP+1)*qcP+M_FTS*SFit.trial+5918860909=CYCLE_LIMIT ∧
  qcM+(REJ_CAP+1)*(qcP+47*qcO)+M_FTS*SFit.trial < CYCLE_LIMIT ∧
  CYCLE_LIMIT≤qcM+(REJ_CAP+1)*(qcP+48*qcO)+M_FTS*SFit.trial :=
 ⟨SFit.sg_room.1,by decide,by decide⟩
end ShrincsGolfCandidate.S2769.Machine
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
abbrev coefPrfEntry : Word:=0x13e0#64
abbrev bodyEntry : Word:=0x1440#64
def driver (body : List (BitVec 32)) :=
 0x0640006f#32 :: (TreeField.prfCode ++ (0x00008067#32 :: body))
def signImage (body : List (BitVec 32)) (extra : List Byte) : Image :=
 signWithNTT Ntt.code (driver body) Ntt.data (extra ++ fTables)
variable (body : List (BitVec 32)) (extra : List Byte)
theorem coefPrf_code : CodeAt (signImage body extra) coefPrfEntry TreeField.prfCode:=by
 refine ⟨by decide,by decide, ?_,⟨0x00008067#32 :: body,rfl⟩⟩
 rw [show TreeField.prfCode.length=23 by rfl]
 decide
theorem coefPrf_ret :
  CodeAt (signImage body extra) (coefPrfEntry+92#64) [0x00008067#32] :=
 ⟨by decide,by decide,by decide,⟨body,rfl⟩⟩
theorem linked (he : extra.length≤63776) (ha : extra.length % 16=0) :
  let im:=signImage body extra
  CodeAt im 0x1004#64 Ntt.code∧im.data.take Ntt.data.length=Ntt.data ∧
  0xfa2660≤dataBase im∧dataBase im+74624+extra.length=RO_SEARCH_F ∧
  im.data.drop (74624+extra.length)=fTables ++ signDataSections.flatMap Prod.snd:=by
 have a:=ntt_f_layout Ntt.code (driver body) Ntt.data extra Ntt.code_length Ntt.data_length he ha
 have len : (extra ++ fTables).length=extra.length+1728:=by
  rw [List.length_append,fTables_length]
 have b:=ntt_layout Ntt.code (driver body) Ntt.data (extra ++ fTables)
  Ntt.code_length Ntt.data_length (by omega) (by omega)
 exact ⟨a.1,b.2.1,a.2⟩
theorem sign_byteSize :
  (signImage body extra).byteSize=127504+4*body.length+extra.length:=by
 have hw : offerBytes.length=32:=by rfl
 change 4*(0x3dc0006f#32 :: (Ntt.code ++ driver body)).length +
  (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
   (offerBytes ++ verifyData)).length=_
 simp only [driver,List.length_cons,List.length_append,List.length_replicate,
  Ntt.code_length,Ntt.data_length,show TreeField.prfCode.length=23 by rfl,
  fTables_length,hw,verifyData_length]
 omega
theorem qcS (he : extra.length≤63776) (ha : extra.length % 16=0)
  (hb : 127504+4*body.length+extra.length < MAX_PROGRAM_BYTES) :
  (signImage body extra).Valid ⟨2754⟩ layout69:=by
 refine ⟨by rw [sign_byteSize];exact hb, ?_,by decide⟩
 have h:=(linked body extra he ha).2.2.1
 intro b mem
 simp only [layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨by decide,Nat.le_trans (by decide) h⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Link
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
abbrev coefConvertEntry (l : Fin 4) : Word:=TreeField.sharedEntry l
abbrev mainEntry : Word:=0x1824#64
def qcK (body : List (BitVec 32)) :=
 hlpPackTail ++ (List.replicate 6 0x00000013#32 ++ (NttBoot.driver 0xcf1ff06f#32 ++ body))
def qcJ (body : List (BitVec 32)) :=
 TreeField.conversionDigitCode ++ (0x00008067#32 :: qcK body)
def qcH (l : Fin 4) (tail : List (BitVec 32)) :=
 TreeField.shortHead l ++ tail
def conversions (body : List (BitVec 32)) :=
 0x3e40006f#32 :: qcH 0 (qcH 1 (qcH 2
  (qcH 3 (TreeField.shortInit ++ qcJ body))))
def convertImage (body : List (BitVec 32)) (extra : List Byte) :=
 signImage (conversions body) extra
variable (body : List (BitVec 32)) (extra : List Byte)
theorem qcL : (conversions body).length=249+body.length:=by
 have headLen (l : Fin 4) : (TreeField.shortHead l).length=4:=rfl
 have initLen : TreeField.shortInit.length=6:=rfl
 simp only [conversions,qcH,qcJ,qcK,
  List.length_cons,List.length_append,List.length_replicate,
  headLen,initLen,TreeField.conversion_digit_length,hlpPackTail_length,NttBoot.driver_length]
 omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_code (l : Fin 4) :
   CodeAt (convertImage body extra) (coefConvertEntry l) (TreeField.shortHead l):=by
 fin_cases l
 · exact ⟨by decide,by decide,by decide,⟨qcH 1 (qcH 2
    (qcH 3 (TreeField.shortInit ++ qcJ body))),rfl⟩⟩
 · exact ⟨by decide,by decide,by decide,⟨qcH 2
    (qcH 3 (TreeField.shortInit ++ qcJ body)),rfl⟩⟩
 · exact ⟨by decide,by decide,by decide,⟨qcH 3 (TreeField.shortInit ++ qcJ body),rfl⟩⟩
 · exact ⟨by decide,by decide,by decide,⟨TreeField.shortInit ++ qcJ body,rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_init :
  CodeAt (convertImage body extra) 0x1484 TreeField.shortInit :=
 ⟨by decide,by decide,by decide,⟨qcJ body,rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_digits :
  CodeAt (convertImage body extra) 0x149c TreeField.conversionDigitCode :=
 ⟨by decide,by decide,by decide,⟨0x00008067#32 :: qcK body,rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_ret :
  CodeAt (convertImage body extra) 0x1568 [0x00008067#32] :=
 ⟨by decide,by decide,by decide,⟨qcK body,rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem convert_tail :
  CodeAt (convertImage body extra) 0x156c hlpPackTail :=
 ⟨by decide,by decide,by decide,
  ⟨List.replicate 6 0x00000013#32 ++ (NttBoot.driver 0xcf1ff06f#32 ++ body),rfl⟩⟩
set_option maxRecDepth 8000 in
theorem convert_driver :
  CodeAt (convertImage body extra) 0x1604 (NttBoot.driver 0xcf1ff06f#32) :=
 ⟨by decide,by decide,by decide,⟨body,rfl⟩⟩
set_option maxRecDepth 4096 in
theorem main_code (h : body.length < 2 ^ 32) :
  CodeAt (convertImage body extra) mainEntry body :=
 ⟨by decide,by decide,by change 0x1824+4*body.length < 2 ^ 64;omega,List.prefix_refl _⟩
theorem convert_byteSize :
  (convertImage body extra).byteSize=128500+4*body.length+extra.length:=by
 rw [convertImage,sign_byteSize,qcL]
 omega
theorem convert_valid (he : extra.length≤63776) (ha : extra.length % 16=0)
  (hb : 128500+4*body.length+extra.length < MAX_PROGRAM_BYTES) :
  (convertImage body extra).Valid ⟨2754⟩ layout69:=by
 apply qcS _ _ he ha
 rw [qcL]
 omega
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
private theorem skip {im : Image} {pc : Word} {w : BitVec 32}
  (hc : CodeAt im pc [w]) (d : BitVec 21)
  (hd : decodeInstruction w=some (.base (.JAL .x0 d)))
  (s : F7) (hp : s.pc=pc) :
  Steps im s 1 1 (s.setPC (pc+signExtend21 d)):=by
 have hf:=(CodeAt.fetch_at hc 0 w rfl s (hp.trans (BitVec.add_zero pc).symm)).trans hd
 have hs:=Steps.of_j hf
 rwa [hp] at hs
theorem main_run (s : F7) (hp : s.pc=0x1000#64) :
  Steps (convertImage body extra) s 3 3 (s.setPC mainEntry):=by
 have h0 : CodeAt (convertImage body extra) 0x1000#64 [0x3dc0006f#32] :=
  ⟨by decide,by decide,by decide,⟨Ntt.code ++ driver (conversions body),rfl⟩⟩
 have h1 : CodeAt (convertImage body extra) 0x13dc#64 [0x0640006f#32] :=
  ⟨by decide,by decide,by decide,⟨TreeField.prfCode ++ (0x00008067#32 :: conversions body),rfl⟩⟩
 have h2 : CodeAt (convertImage body extra) bodyEntry [0x3e40006f#32] :=
  ⟨by decide,by decide,by decide,⟨(conversions body).tail,rfl⟩⟩
 have a:=skip h0 0x3dc#21 rfl s hp
 have b:=skip h1 100#21 rfl (s.setPC 0x13dc#64) rfl
 have c:=skip h2 996#21 rfl (s.setPC bodyEntry) rfl
 exact (a.trans b).trans c
end ShrincsGolfCandidate.S2769.Machine.Survive.Link
