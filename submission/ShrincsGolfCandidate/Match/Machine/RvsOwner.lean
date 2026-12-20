import ShrincsGolfCandidate.Match.Machine.FtsSignAll
local notation "ED"=>BitVec.ofNat 64
local notation "F7"=>RiscvZkvm.Rv64.MachineState
local notation "GB"=>ShrincsGolfCandidate.S2795.Machine.Base.RegsPreserved
local notation "GR"=>ShrincsGolfCandidate.S2795.Machine.Base.MemEqOutside
local notation "HJ"=>ShrincsGolfCandidate.M167_2832.Machine.Rv.CodeAt
local notation "HM"=>ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_toNat_of_lt
local notation "HX"=>ShrincsGolfCandidate.S2795.Machine.Base.SymState.regsPreserved
local notation "IS"=>BitVec.eq_of_toNat_eq
local notation "IT"=>BitVec.add_zero
local notation "IU"=>ShrincsGolfCandidate.S2795.Machine.Base.bv_ofNat_add
local notation "IZ"=>BitVec.toNat_ofNat
local notation "JL"=>List.not_mem_nil
namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
def ownerCode : List (BitVec 32):=[
 0x00001337#32,0x0e033303#32,0xfe113c23#32,0xfe813823#32,0xfe913423#32,0xff213023#32,0xfd313c23#32,0xfd413823#32,
 0xfd513423#32,0xfd613023#32,0xfb713c23#32,0xfb813823#32,0xfb913423#32,0xfba13023#32,0xf9b13c23#32,0x000042b7#32,
 0x50a2b023#32,0x50f2b423#32,0x50d2b823#32,0x50e2bc23#32,0x03059393#32,0x00730433#32,0x00e00313#32,0x06650463#32,
 0x0a050a63#32,0x00100313#32,0x02651463#32,0x00300313#32,0x00459393#32,0x1ff3f393#32,0x0085de13#32,0x009e1e13#32,
 0x01c383b3#32,0x0055de13#32,0x007e7e13#32,0x0140006f#32,0x00200313#32,0x00359393#32,0x1ff3f393#32,0x0065de13#32,
 0x5262b823#32,0x5262bc23#32,0x00839393#32,0x005e1e13#32,0x01c383b3#32,0x000b04b7#32,0x007484b3#32,0x10000a93#32,
 0x0e80006f#32,0x0027cd03#32,0x000013b7#32,0x2503bd83#32,0x00100313#32,0x5262b823#32,0x5262bc23#32,0x00659493#32,
 0x000503b7#32,0x007484b3#32,0x01000a93#32,0x00100b13#32,0x2000ebb7#32,0x300b8b93#32,0x00068c13#32,0x00002cb7#32,
 0x00400a13#32,0x00000993#32,0x0005c937#32,0x40090913#32,0x1240006f#32,0x00300313#32,0x5262b823#32,0x5262bc23#32,
 0x00060493#32,0x00459913#32,0x00000993#32,0x0005ca37#32,0x400a0a13#32,0x0040006f#32,0x01390333#32,0x1ff37313#32,
 0x00631313#32,0x00930333#32,0x00033603#32,0x00833683#32,0x01033703#32,0x02033783#32,0x02833803#32,0x03033883#32,
 0x01099393#32,0x40038513#32,0x00040593#32,0x2d4000ef#32,0x08700693#32,0x31c000ef#32,0x00aa3023#32,0x00ba3423#32,
 0x00ca3823#32,0x020a0a13#32,0x00198993#32,0x01000313#32,0xfa6994e3#32,0x0040006f#32,0x0005c4b7#32,0x40048493#32,
 0x02000a93#32,0x0040006f#32,0x000042b7#32,0x5302b303#32,0x5002b383#32,0x5082be03#32,0x5102be83#32,0x5382bf03#32,
 0x00c39f93#32,0x01c31513#32,0x00af8fb3#32,0x300f8b93#32,0x000e3503#32,0x00331593#32,0x00b55533#32,0x0ff57d13#32,
 0x00001637#32,0x00c585b3#32,0x2405bd83#32,0x007e4683#32,0x006686b3#32,0x00569693#32,0x00002737#32,0x00e68cb3#32,
 0x406f07b3#32,0x00fed7b3#32,0x0017cc13#32,0x00200a13#32,0x006a1a33#32,0x00000b13#32,0x00000993#32,0x5182b903#32,
 0x00030a63#32,0x00038863#32,0x0005c937#32,0x20090913#32,0x0040006f#32,0x0004b503#32,0x0084b583#32,0x0104b603#32,
 0xfffb0293#32,0x00567633#32,0x01099313#32,0x006b86b3#32,0x00040713#32,0x00000793#32,0x000b0893#32,0x03899c63#32,
 0x41bd0833#32,0x128000ef#32,0x00acb023#32,0x00bcb423#32,0x00ccb823#32,0x01099313#32,0x006b86b3#32,0x00040713#32,
 0x41bd07b3#32,0x000d8813#32,0x000b0893#32,0x100000ef#32,0x00c0006f#32,0x000d0813#32,0x0f4000ef#32,0x00a93023#32,
 0x00b93423#32,0x00c93823#32,0x015484b3#32,0x02090913#32,0x00198993#32,0xf94990e3#32,0x2000e2b7#32,0x30028293#32,
 0xec5b8ce3#32,0x000042b7#32,0x5302b303#32,0x5002b383#32,0x08030263#32,0x08038063#32,0x0005c4b7#32,0x20048493#32,
 0x20048913#32,0x00000993#32,0x001a5a13#32,0x200b8b93#32,0x0040006f#32,0x0004b603#32,0x0084b683#32,0x0104b703#32,
 0x0204b783#32,0x0284b803#32,0x0304b883#32,0x01099313#32,0x006b8533#32,0x00040593#32,0x128000ef#32,0x08700693#32,
 0x170000ef#32,0x00a93023#32,0x00b93423#32,0x00c93823#32,0x04048493#32,0x02090913#32,0x00198993#32,0xfb499ce3#32,
 0x000042b7#32,0x5302b303#32,0xfff30313#32,0x5262b823#32,0xe49ff06f#32,0xff813083#32,0xff013403#32,0xfe813483#32,
 0xfe013903#32,0xfd813983#32,0xfd013a03#32,0xfc813a83#32,0xfc013b03#32,0xfb813b83#32,0xfb013c03#32,0xfa813c83#32,
 0xfa013d03#32,0xf9813d83#32,0x00008067#32,0x0a080863#32,0x00050e13#32,0x00058e93#32,0x00060f13#32,0x00001537#32,
 0x00e53423#32,0x02053023#32,0x02053423#32,0x02053823#32,0x02053c23#32,0x00000293#32,0x04000593#32,0x00001637#32,
 0x04060613#32,0x08700713#32,0x00079663#32,0x00088463#32,0x08f00713#32,0x02179313#32,0x0066e6b3#32,0x00100893#32,
 0x02189893#32,0x028f1393#32,0x0076e333#32,0x00653023#32,0x01c53823#32,0x01d53c23#32,0x00000073#32,0x00063e03#32,
 0x00863e83#32,0x01063f83#32,0x02efffb3#32,0x08700713#32,0x007e9e93#32,0x007ede93#32,0x039f9393#32,0x007eeeb3#32,
 0x007fdf13#32,0x011686b3#32,0xfff80813#32,0xfa081ce3#32,0x000e0513#32,0x000e8593#32,0x000f0613#32,0x00008067#32,
 0x00001337#32,0x00189393#32,0x00e3e3b3#32,0x02839393#32,0x007563b3#32,0x00733023#32,0x00b33423#32,0x00c33823#32,
 0x00d33c23#32,0x02f33023#32,0x03033423#32,0x02033823#32,0x02033c23#32,0x00000293#32,0x00030513#32,0x04000593#32,
 0x00001637#32,0x04060613#32,0x00000073#32,0x00008067#32,0x000012b7#32,0x04028293#32,0x0002b503#32,0x0082b583#32,
 0x0102b303#32,0x02d37333#32,0x00759593#32,0x0075d593#32,0x03931393#32,0x0075e5b3#32,0x00735613#32,0x00008067#32]
theorem owner_fits : ownerCode.length≤304:=by decide
namespace RvsOwn
theorem code_length : ownerCode.length=304:=rfl
abbrev pcO (i : Nat) : Word:=0x5a98#64+ED (4*i)
abbrev oc (i n : Nat):=(ownerCode.drop i).take n
macro "own_block " n:ident i:num k:num : command =>
 `(shrincs_block $n := symRun {} (oc $i $k) (pcO $i) $k)
own_block bE0 0 24
own_block bE1 24 1
own_block bE2 25 2
own_block bE3 27 9
own_block bMID2 36 13
own_block bMIDC 40 9
own_block bR14 49 20
own_block bR0 69 9
own_block bML1 78 14
own_block bML2 92 2
own_block bML3 94 7
own_block bML4 101 1
own_block bCLIMB 102 4
own_block bLV0 106 31
own_block bLV1 137 1
own_block bLV2 138 3
own_block bCL1 141 11
own_block bCL2 152 2
own_block bCL3 154 10
own_block bCL4 164 1
own_block bCLF 165 2
own_block bCLS 167 7
own_block bD0 174 3
own_block bD1 177 4
own_block bD2 181 1
own_block bD3 182 7
own_block bNL1 189 10
own_block bNL2 199 2
own_block bNL3 201 7
own_block bNL4 208 5
own_block bEX 213 14
theorem ql2 : oc 227 45=CODE_run_chain:=by decide
theorem ql3 : oc 272 20=CODE_hash_merge_m:=by decide
theorem qmn : oc 292 12=CODE_hout_node_c1:=by decide
variable {im : Image} {s t : F7}
theorem code_sub (hc : HJ im 0x5a98 ownerCode) (i k : Nat) (hk : i+k≤304) :
 HJ im (pcO i) (oc i k):=CodeAt.sub hc i k hk
theorem blk {cfg : Config} {i k f : Nat} {r : Result} (hr : symRun cfg (oc i k) (pcO i) f=some r)
  (hc : HJ im 0x5a98 ownerCode) (hk : i+k≤304) (hpc : s.pc=pcO i) (ho : r.obligs s) :
  Steps im s r.steps r.cycles (r.toState s) :=
 symRun_sound hr (code_sub hc i k hk) s hpc ho
def Run (im : Image) (s : F7) {α : Type} (p : OracleComp HashSpec α) (K B : Nat)
  (P : F7 → α → Prop) : Prop :=
 SimRun im s p K (fun t a c => P t a∧c.cycles≤ORACLE_QUERY_RISCV_CYCLES*c.blocks+K∧c.blocks≤B)
section RunTools
variable {α β : Type} {K K' B B' : Nat}
theorem Run.mono {p : OracleComp HashSpec α} {P Q : F7 → α → Prop} (h : Run im s p K B P)
  (hK : K≤K') (hB : B≤B') (hP : ∀ t a,P t a→Q t a) : Run im s p K' B' Q :=
 SimRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1,by omega,by omega⟩
theorem Run.ret {a : α} {P : F7 → α → Prop} (h : P s a) : Run im s (pure a) 0 0 P :=
 (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c hc _ => by
  obtain ⟨rfl,rfl,rfl⟩:=hc;exact ⟨h,Nat.zero_le _,le_rfl⟩
theorem Run.steps {p : OracleComp HashSpec α} {P : F7 → α → Prop} {k c : Nat}
  (hs : Steps im s k c t) (hk : k≤c) (h : Run im t p K B P) : Run im s p (c+K) B P :=
 (SimRun.steps_then hs h).conseq (by omega) fun u a c' hc _ => by
  obtain ⟨c1,⟨h1,h2,h3⟩,_,rfl⟩:=hc
  exact ⟨h1,by simp only [ExecCost.add,Nat.zero_add];omega,by simp only [ExecCost.add,Nat.zero_add];omega⟩
theorem Run.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
  {P : F7 → α → Prop} {Q : F7 → β → Prop}
  (h : Run im s p K B P) (h' : ∀ t a,P t a→Run im t (f a) K' B' Q) : Run im s (p >>= f) (K+K') (B+B') Q :=
 (SimRun.bind h (P₂ := fun _ _ _ t a c => Q t a∧c.cycles≤ORACLE_QUERY_RISCV_CYCLES*c.blocks+K'∧c.blocks≤B')
  fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
  obtain ⟨_,_,c1,c2,⟨_,h2,h3⟩,_,⟨h4,h5,h6⟩,_,rfl⟩:=hc
  exact ⟨h4,by simp only [ExecCost.add,Nat.mul_add];omega,by simp only [ExecCost.add];omega⟩
theorem Run.andThen {p : OracleComp HashSpec α} {P Q : F7 → α → Prop} {c : Nat} (h : Run im s p K B P)
  (h' : ∀ t a,P t a → ∃ u k,k≤c∧Steps im t k c u∧Q u a) : Run im s p (K+c) B Q:=by
 have h2 : Run im s (p >>= pure) (K+c) (B+0) Q:=Run.bind h fun t a ha => by
  obtain ⟨u,k,hk,hs,hq⟩:=h' t a ha
  exact Run.steps hs hk (Run.ret hq)
 rwa [bind_pure] at h2
theorem Run.seq {f : Nat→OracleComp HashSpec α} {n : Nat} (Inv : Nat→List α → F7→Prop)
    (h : ∀ i as u,i < n→as.length=i→Inv i as u→Run im u (f i) K B fun t a => Inv (i+1) (as ++ [a]) t)
    (h0 : Inv 0 [] s) :
    Run im s (seqM f n 0) (n*K) (n*B) fun t as => as.length=n∧Inv n as t:=by
  have key : ∀ m i as u,i+m=n→as.length=i→Inv i as u →
      Run im u (seqM f m i) (m*K) (m*B) fun t bs => (as ++ bs).length=n∧Inv n (as ++ bs) t:=by
    intro m
    induction m with
    | zero => intro i as u hi hl hI;obtain rfl : i=n:=by omega
              simp only [Nat.zero_mul];exact Run.ret (by simpa using ⟨hl,hI⟩)
    | succ m ih =>
      intro i as u hi hl hI
      have h1:=Run.bind (h i as u (by omega) hl hI) (f:=fun a => seqM f m (i+1) >>= fun bs => pure (a :: bs))
        (K':=m*K) (B':=m*B) (Q:=fun t bs => (as ++ bs).length=n∧Inv n (as ++ bs) t) fun t a ha => by
          have h2:=Run.bind (ih (i+1) (as ++ [a]) t (by omega) (by simp [hl]) ha) (f:=fun bs => pure (a :: bs))
            (K':=0) (B':=0) (Q:=fun t bs => (as ++ bs).length=n∧Inv n (as ++ bs) t) fun t bs hb =>
              Run.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul];omega) (by rw [Nat.succ_mul];omega) fun _ _ h => h
  simpa using key n 0 [] s (by omega) rfl h0
end RunTools
theorem shl_nat (a k : Nat) : ED a <<< k=ED (a*2 ^ k):=by
 apply IS
 rw [BitVec.toNat_shiftLeft,IZ,IZ,Nat.shiftLeft_eq,Nat.mod_mul_mod]
theorem shr_nat {a : Nat} (k : Nat) (h : a < 2 ^ 64) : ED a >>> k=ED (a / 2 ^ k):=by
 have : a / 2 ^ k≤a:=Nat.div_le_self _ _
 apply IS
 rw [BitVec.toNat_ushiftRight,HM h,HM (by omega),Nat.shiftRight_eq_div_pow]
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : ED a=ED b↔a=b :=
  ⟨fun h => by have:=congrArg BitVec.toNat h;rwa [HM ha,HM hb] at this,
    fun h => by rw [h]⟩
theorem qlT {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (ED a != ED b) = !decide (a=b):=by
 by_cases h : a=b
 · subst h;simp
 · have : ED a≠ED b:=fun e => h ((ofNat_inj ha hb).1 e)
   simp [this,h]
theorem av8 {a : Nat} (h8 : a % 8=0) (h : a+8≤0x1000000) : accessValid (ED a) 8=true :=
 accessValid_of_nat _ 8 (by rw [HM (by omega)];exact h) (by rw [HM (by omega)];exact h8)
theorem av1 {a : Nat} (h : a+1≤0x1000000) : accessValid (ED a) 1=true :=
 accessValid_of_nat _ 1 (by rw [HM (by omega)];exact h) (Nat.mod_one _)
theorem qlh {rs : List (Nat × Nat)} (h : GR rs s t) {a : Nat} (ha : a < 2 ^ 64)
  (hr : ∀ r ∈ rs,a < r.1∨r.2≤a) : t.getMem (ED a)=s.getMem (ED a) :=
 h _ (by rwa [HM ha])
def Nd (s : F7) (a : Nat) (nd : Node) : Prop :=
 s.getMem (ED a)=nodeLo0 nd∧s.getMem (ED (a+8))=nodeLo1 nd ∧
  s.getMem (ED (a+16))=ED (nodeHiBit nd)
theorem qlE {a : Nat} {nd : Node} : NodeAt s (ED a) nd↔Nd s a nd:=by
 simp only [NodeAt,Nd,IU]
theorem Nd.frame {rs : List (Nat × Nat)} {a : Nat} {nd : Node} (h : Nd s a nd) (hm : GR rs s t)
    (ha : a+24≤2 ^ 64) (hr : ∀ r ∈ rs,a+24≤r.1∨r.2≤a) : Nd t a nd :=
  ⟨(qlh hm (by omega) fun r h => by have:=hr r h;omega).trans h.1,
    (qlh hm (by omega) fun r h => by have:=hr r h;omega).trans h.2.1,
    (qlh hm (by omega) fun r h => by have:=hr r h;omega).trans h.2.2⟩
theorem store3 {k0 k1 k2 : Addr} {v0 v1 v2 : E} {a : Nat} {nd : Node}
   (ht : ∀ x,t.getMem x=memEval s [(k2,v2),(k1,v1),(k0,v0)] x)
   (ha : a+24≤2 ^ 64) (h0 : k0.eval s=ED a) (h1 : k1.eval s=ED (a+8))
   (h2 : k2.eval s=ED (a+16))
   (e0 : v0.eval s=nodeLo0 nd) (e1 : v1.eval s=nodeLo1 nd) (e2 : v2.eval s=ED (nodeHiBit nd)) :
   Nd t a nd∧GR [(a,a+24)] s t:=by
 refine ⟨⟨?_, ?_, ?_⟩,fun x hx => ?_⟩
 · rw [ht];simp only [memEval,h0,h1,h2,e0]
   rw [if_neg (by rw [ofNat_inj (by omega) (by omega)];omega),
    if_neg (by rw [ofNat_inj (by omega) (by omega)];omega),if_true]
 · rw [ht];simp only [memEval,h0,h1,h2,e1]
   rw [if_neg (by rw [ofNat_inj (by omega) (by omega)];omega),if_true]
 · rw [ht];simp only [memEval,h0,h1,h2,e2,if_true]
 · have hx:=hx _ (List.mem_singleton.mpr rfl)
   have hn : ∀ k,k < 24→x≠ED (a+k):=by
    rintro k hk rfl;rw [HM (by omega)] at hx;simp only at hx;omega
   rw [ht];simp only [memEval,h0,h1,h2]
   rw [if_neg (hn 16 (by omega)),if_neg (hn 8 (by omega)),if_neg (by simpa using hn 0 (by omega))]
def Fr (cl : List Reg) (rs : List (Nat × Nat)) (s t : F7) : Prop:=GB cl s t∧GR rs s t
theorem Fr.refl (cl : List Reg) (rs : List (Nat × Nat)) (s : F7) : Fr cl rs s s :=
 ⟨fun _ _ => rfl,fun _ _ => rfl⟩
def Sub (rs rs' : List (Nat × Nat)) : Prop := ∀ r ∈ rs, ∃ r' ∈ rs',r'.1≤r.1∧r.2≤r'.2
theorem MemEqOutside.sub {rs rs' : List (Nat × Nat)} (h : GR rs s t) (hs : Sub rs rs') :
  GR rs' s t :=
 h.mono fun a ha r hr' => by obtain ⟨r',h1,h2,h3⟩:=hs r hr';have:=ha r' h1;omega
theorem Fr.weaken {cl cl' : List Reg} {rs rs' : List (Nat × Nat)} (h : Fr cl rs s t) (hc : ∀ r ∈ cl,r ∈ cl')
  (hr : Sub rs rs') : Fr cl' rs' s t :=
 ⟨h.1.mono hc,MemEqOutside.sub h.2 hr⟩
theorem Fr.trans {u : F7} {cl : List Reg} {rs : List (Nat × Nat)} (h : Fr cl rs s t) (h' : Fr cl rs t u) :
  Fr cl rs s u :=
 ⟨h.1.trans h'.1 (fun _ h => h) fun _ h => h,h.2.trans h'.2⟩
theorem frR {r : Result} {cl : List Reg} (h : regFilePreserved cl r.st.regs=true) (hm : r.st.mem=[])
  (rs : List (Nat × Nat)) : Fr cl rs s (r.toState s) :=
 ⟨HX h s _,fun a _ => SymState.memEq_of_nil hm s _ a⟩
def Arr (s : F7) (A n : Nat) (g : Nat→Node) : Prop := ∀ j < n,Nd s (A+32*j) (g j)
theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) :
   (as ++ [a]).getD j d=if j < as.length then as.getD j d else if j=as.length then a else d:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_append]
 split_ifs with h1 h2
 · rfl
 · simp [h2]
 · rw [List.getElem?_eq_none (by simp;omega)];rfl
theorem Arr.frame {A n : Nat} {g : Nat→Node} {rs : List (Nat × Nat)} (h : Arr s A n g) (hm : GR rs s t)
  (hA : A+32*n≤2 ^ 64) (hr : ∀ r ∈ rs,A+32*n≤r.1∨r.2≤A) : Arr t A n g :=
 fun j hj => (h j hj).frame hm (by omega) fun r h' => by have:=hr r h';omega
open Lean.Parser.Tactic in
macro "ev " "[" xs:simpLemma,* "]" : tactic =>
 `(tactic| simp only [Result.toState_getReg,Result.toState_pc,Result.obligs,Oblig.all,Oblig.holds,Addr.eval,
  E.eval,BinOp.eval,CmpOp.eval,RegFile.get,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod, $xs,*])
abbrev hbR : Nat × Nat:=(0x1000,0x1060)
def qlx (r d : Nat) : Nat:=if r=14∧d=2 then 1 else 0
theorem chainCall (hc : HJ im 0x5a98 ownerCode) (hpc : s.pc=pcO 227) {R : Word}
  (hR : s.getReg .x1 &&& ~~~1#64=R) (pos r ow d j st n : Nat) (nd : Node)
  (hb : st+n < 128) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13=packHdr0 0 KIND_BGS_GUARD r j d 0 0)
  (h14 : s.getReg .x14=ED (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15=ED st)
  (h16 : s.getReg .x16=ED n) (h17 : s.getReg .x17=ED (qlx r d)) :
  Run im s (ftsChainM pos r ow d j st n nd) (26+21*n) n fun t x =>
   t.pc=R∧NodeRegs t .x10 .x11 .x12 x∧Fr callerClob [hbR] s t:=by
 have hcode : CodeAt im (pcO 227) CODE_run_chain:=by rw [← ql2];exact code_sub hc 227 45 (by decide)
 rw [← chainIdeal_eq_ftsChainM]
 refine (runChain_spec hcode s hpc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st n _ nd hb h.1 h.2.1 h.2.2 h13 h14 h15 h16
  (by rw [h17,qlx];by_cases hh : r=14∧d=2 <;> simp [hh])).conseq (by omega) ?_
 rintro t x c ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩ _
 exact ⟨⟨h1.trans hR,⟨h2,h3,h4⟩,h5.mono (by decide),h6⟩,by rw [h9];nlinarith,h9.le⟩
theorem mergeCall (hc : HJ im 0x5a98 ownerCode) (hpc : s.pc=pcO 272) {R : Word}
  (hR : s.getReg .x1 &&& ~~~1#64=R) (kind r w j d : Nat) (a b : Node)
  (h10 : s.getReg .x10=packHdr0 0 kind r j d 0 0) (h11 : s.getReg .x11=ED w)
  (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
  Run im s (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a,b])) 20 1 fun t x =>
   t.pc=R∧HoutAt t x∧Fr callerClob [hbR] s t:=by
 have hcode : CodeAt im (pcO 272) CODE_hash_merge_m:=by rw [← ql3];exact code_sub hc 272 20 (by decide)
 refine (hashMergeN_spec hcode s hpc kind r w j d 0 a b h10 h11 ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).conseq le_rfl ?_
 rintro t x c ⟨h1,h2,h3,h4,h5,h6,h7,rfl⟩ _
 refine ⟨⟨h1.trans hR,fun i hi => ?_,h6.mono (by decide),h7⟩,by simp only;omega,le_rfl⟩
 rcases (show i=0∨i=1∨i=2∨i=3 by omega) with rfl | rfl | rfl | rfl
 exacts [h2,h3,h4,h5]
theorem ql9 (hc : HJ im 0x5a98 ownerCode) (hpc : s.pc=pcO 292) {R : Word}
  (hR : s.getReg .x1 &&& ~~~1#64=R) {x : BitVec 256} (h13 : s.getReg .x13=135#64) (h : HoutAt s x) :
  ∃ t,Steps im s 12 15 t∧t.pc=R∧NodeRegs t .x10 .x11 .x12 (chainNodeOf x)∧Fr callerClob [] s t:=by
 have hcode : CodeAt im (pcO 292) CODE_hout_node_c1:=by rw [← qmn];exact code_sub hc 292 12 (by decide)
 obtain ⟨t,h0,h1,h2,h3,h4,h5,h6⟩ :=
  houtNodeChain_spec hcode s hpc x h13 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
 exact ⟨t,h0,h1.trans hR,⟨h2,h3,h4⟩,h5.mono (by decide),fun a _ => h6 a⟩
theorem qlS (pos r ow d j : Nat) : ∀ a st b nd,ftsChainM pos r ow d j st (a+b) nd =
    ftsChainM pos r ow d j st a nd >>= ftsChainM pos r ow d j (st+a) b
  | 0,st,b,nd => by simp [ftsChainM]
  | a+1,st,b,nd => by
    rw [show a+1+b=a+b+1 by omega]
    simp only [ftsChainM,bind_assoc]
    refine bind_congr fun x => ?_
    rw [qlS pos r ow d j a (st+1) b,show st+1+a=st+(a+1) by omega]
theorem query_inj {α : Type} {q q' : Query} {g g' : BitVec 256→OracleComp HashSpec α}
  (h : (hQuery q >>= g)=(hQuery q' >>= g')) : q=q'∧g=g':=by
 have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec α)=PFunctor.FreeM.liftBind q' g':=h
 cases h';exact ⟨rfl,rfl⟩
theorem qlV {β : Type} {R : Execution → β → Nat→Nat→Prop} {E : OracleComp HashSpec Execution} {q : Query}
    {g : BitVec 256→OracleComp HashSpec β} (h : ExecSim R E (hQuery q >>= g)) :
    ∃ f,E=(hQuery q >>= f) ∧ ∀ a,ExecSim (fun e b blks calls => R e b (q.blocks+blks) (1+calls)) (f a) (g a):=by
  generalize hI : (hQuery q >>= g)=I at h
  cases h with
  | pure _ =>
    have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec β)=PFunctor.FreeM.pure _:=hI
    cases h'
  | query_bind h =>
    obtain ⟨rfl,rfl⟩:=query_inj hI
    exact ⟨_,rfl,h⟩
theorem ql4 {X β : Type} [Inhabited X] (p : OracleComp HashSpec X) (G : X→X→OracleComp HashSpec β) :
    ∀ (R : Execution → β → Nat→Nat→Prop) (E : OracleComp HashSpec Execution),
      (∀ y,ExecSim R E (p >>= fun x => G x y))→ExecSim R E (p >>= fun x => G x x):=by
  induction p using OracleComp.inductionOn with
  | pure a => intro R E h;exact h a
  | query_bind q k ih =>
    intro R E h
    obtain ⟨f,rfl,_⟩:=qlV (g:=fun u => k u >>= fun x => G x default) (h default)
    refine ExecSim.query_bind (g:=fun u => k u >>= fun x => G x x) fun a => ih a _ _ fun y => ?_
    obtain ⟨f',hf,h'⟩:=qlV (g:=fun u => k u >>= fun x => G x y) (h y)
    obtain ⟨_,rfl⟩:=query_inj hf
    exact h' a
theorem ql5 {X α : Type} [Inhabited X] {image : Image} {s : F7} {p : OracleComp HashSpec X} {g : X→OracleComp HashSpec α} {m : Nat}
  {P : F7 → α → ExecCost→Prop} (h : SimRun image s (p >>= g) m P) :
  SimRun image s (p >>= fun x => g x >>= fun a => pure (a,x)) m (fun t b c => P t b.1 c):=by
 classical
 obtain ⟨I,hI⟩ : ∃ I,I=(p >>= fun x => g x >>= fun a => pure (a,x)):=⟨_,rfl⟩
 have ex : ∀ a,Out (p >>= g) a → ∃ x,Out I (a,x):=fun a ha => ha (fun a => ∃ x,Out I (a,x)) <|
  (Out.all p).bind fun x hx => (Out.all (g x)).mono fun a ha => ⟨x,hI ▸ hx.bind (ha.bind (Out.pure _))⟩
 obtain ⟨f,hf1,hf2⟩ : ∃ f : α → X→X,(∀ a y,Out (p >>= g) a→Out I (a,f a y)) ∧ ∀ a y,Out I (a,y)→f a y=y :=
  ⟨fun a y => if Out I (a,y) then y else if h : ∃ x,Out I (a,x) then h.choose else y,fun a y ha => by
   dsimp only;split_ifs with h1 h2
   · exact h1
   · exact h2.choose_spec
   · exact absurd (ex a ha) h2,fun a y h => if_pos h⟩
 intro fuel hfuel β cont R hcont
 rw [← hI] at hcont ⊢
 rw [← PathInv.congr (f:=fun b => cont (b.1,f b.1 b.2)) ((Out.all I).mono fun b hb => by rw [hf2 b.1 b.2 hb]),hI]
 have:=ql4 p (fun x y => g x >>= fun a => cont (a,f a y)) R (Riscv.execute image fuel s) fun y => by
  have:=h fuel hfuel (fun a => cont (a,f a y)) R fun t a c hp hc => hcont t (a,f a y) c ⟨hp.1,hf1 a y hp.2⟩ hc
  simpa only [bind_assoc] using this
 simpa only [bind_assoc,pure_bind] using this
theorem qlZ {U pos r ow d j e : Nat} {nd : Node} {K B : Nat} {P : F7→Node→Prop}
  (he : e≤CodeW.capAt U ow r d) (h : Run im s (ftsChainM pos r ow d j 0 (CodeW.capAt U ow r d) nd) K B P) :
  Run im s (ftsChainSaveM U pos r ow d j e nd) K B fun t b => P t b.1:=by
 have e1:=qlS pos r ow d j (CodeW.capAt U ow r d - e) 0 e nd
 rw [Nat.sub_add_cancel he,Nat.zero_add] at e1
 rw [e1] at h
 exact ql5 h
structure CL where
 (U pos r ow d : Nat) (ds : List Nat) (inp st n out sib slot : Nat) (g : Nat→Node)
namespace CL
def cap (c : CL) : Nat:=CodeW.capAt c.U c.ow c.r c.d
def e (c : CL) : Nat:=c.ds.getD c.d 0
def flag (c : CL) : Nat:=qlx c.r c.d
def hdr (c : CL) : Nat:=0x300+c.r*4096+c.d*2 ^ 28
def w1 (c : CL) : Nat:=bgsWord1 c.pos 0 c.ow
def wr (c : CL) : List (Nat × Nat) :=
 [hbR,(c.out,c.out+32*c.n),if c.sib < c.n then (c.slot,c.slot+24) else (0,0)]
end CL
def ql6 (f : Nat) (x : Word) : Word:=if f=1 then 0 else x
theorem qmc {f : Nat} (hf : f≤1) (x : Word) : x &&& (ED f+18446744073709551615#64)=ql6 f x:=by
  rcases (show f=0∨f=1 by omega) with rfl | rfl
  · simp only [ql6,show (0 : Nat)≠1 by decide,if_false]
    rw [show BitVec.ofNat 64 0+18446744073709551615#64=BitVec.allOnes 64 by decide,BitVec.and_allOnes]
  · simp only [ql6,if_true]
    rw [show BitVec.ofNat 64 1+18446744073709551615#64=0#64 by decide,BitVec.and_zero];rfl
theorem qmd (r d : Nat) : qlx r d≤1:=by unfold qlx;split <;> omega
theorem hdr_eq {k r j d : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32) :
  ED (k*256+r*4096+d*2 ^ 28)+ED j <<< 16=packHdr0 0 k r j d 0 0:=by
 rw [shl_nat,IU]
 unfold packHdr0
 rw [Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hd]
 congr 1;omega
theorem qmr {a b : Nat} (h : a % 8=0) : (a*b) % 8=0:=by rw [Nat.mul_mod,h,Nat.zero_mul,Nat.zero_mod]
structure CL.Ok (c : CL) : Prop where
 r : c.r < 15
 d : c.d < 4
 n : c.n≤16
 e : c.e≤c.cap
 cap : c.cap≤17
 in8 : c.inp % 8=0
 st8 : c.st % 8=0
 inB : c.inp+c.st*c.n+24≤0x1000000
 out8 : c.out % 8=0
 outB : c.out+32*c.n≤0x1000000
 sl8 : c.slot % 8=0
 slB : c.slot+24≤0x1000000
 hbi : 0x1060≤c.inp
 hbo : 0x1060≤c.out
 hbs : 0x1060≤c.slot
 io : c.inp+c.st*c.n+24≤c.out∨c.out+32*c.n≤c.inp
 is : c.inp+c.st*c.n+24≤c.slot∨c.slot+24≤c.inp
 os : c.out+32*c.n≤c.slot∨c.slot+24≤c.out
 sib : c.sib < 2 ^ 64
 w1 : c.w1 < 2 ^ 64
def InAt (s : F7) (c : CL) : Prop :=
 ∀ j < c.n,s.getMem (ED (c.inp+c.st*j))=nodeLo0 (c.g j) ∧
  s.getMem (ED (c.inp+c.st*j+8))=nodeLo1 (c.g j) ∧
  ql6 c.flag (s.getMem (ED (c.inp+c.st*j+16)))=ED (nodeHiBit (c.g j))
structure CL.Regs (c : CL) (s : F7) (j : Nat) : Prop where
 x8 : s.getReg .x8=W c.w1
 x9 : s.getReg .x9=W (c.inp+c.st*j)
 x18 : s.getReg .x18=W (c.out+32*j)
 x19 : s.getReg .x19=W j
 x20 : s.getReg .x20=W c.n
 x21 : s.getReg .x21=W c.st
 x22 : s.getReg .x22=W c.flag
 x23 : s.getReg .x23=W c.hdr
 x24 : s.getReg .x24=W c.sib
 x25 : s.getReg .x25=W c.slot
 x26 : s.getReg .x26=W c.cap
 x27 : s.getReg .x27=W c.e
theorem CL.Regs.keep {c : CL} {j : Nat} (h : c.Regs s j) {cl : List Reg} (hp : GB cl s t)
  (hc : ∀ r ∈ cl,r ∉ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) : c.Regs t j:=by
 have k : ∀ r ∈ [Reg.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27],t.getReg r=s.getReg r :=
  fun r hr => hp r fun h => hc r h hr
 exact ⟨(k _ (by simp)).trans h.x8,(k _ (by simp)).trans h.x9,(k _ (by simp)).trans h.x18,(k _ (by simp)).trans h.x19,
  (k _ (by simp)).trans h.x20,(k _ (by simp)).trans h.x21,(k _ (by simp)).trans h.x22,(k _ (by simp)).trans h.x23,
  (k _ (by simp)).trans h.x24,(k _ (by simp)).trans h.x25,(k _ (by simp)).trans h.x26,(k _ (by simp)).trans h.x27⟩
structure CL.Inv (c : CL) (s0 : F7) (j : Nat) (as : List (Node × Node)) (u : F7) : Prop where
 pc : u.pc=if j < c.n then pcO 141 else pcO 174
 regs : c.Regs u j
 keep : GB allClob s0 u
 mem : GR c.wr s0 u
 arr : Arr u c.out j fun k => (as.getD k (0,0)).1
 edge : c.sib < j→Nd u c.slot (as.getD c.sib (0,0)).2
theorem InAt.frame {c : CL} (ok : c.Ok) (h : InAt s c) (hm : GR c.wr s t) : InAt t c:=by
 intro j hj
 have hm' : c.st*j≤c.st*c.n:=Nat.mul_le_mul_left _ hj.le
 have hio:=ok.io;have his:=ok.is;have:=ok.hbi;have:=ok.inB
 have q : ∀ k≤16,t.getMem (ED (c.inp+c.st*j+k))=s.getMem (ED (c.inp+c.st*j+k)) :=
  fun k hk => qlh hm (by omega) fun r hr => by
   simp only [CL.wr,List.mem_cons,JL,or_false] at hr
   rcases hr with rfl | rfl | rfl
   · right;simp only;omega
   · simp only;omega
   · split <;> simp only <;> omega
 obtain ⟨a,b,d⟩:=h j hj
 refine ⟨(q 0 (by omega)).trans a,(q 8 (by omega)).trans b, ?_⟩
 rw [q 16 (by omega)];exact d
theorem qme (hc : HJ im 0x5a98 ownerCode) {c : CL} (ok : c.Ok) {j : Nat} (hj : j < c.n) (hpc : s.pc=pcO 141)
    (rg : c.Regs s j) (hin : InAt s c) :
    ∃ t,Steps im s 11 11 t∧t.pc=(if j=c.sib then pcO 152 else pcO 165)∧NodeRegs t .x10 .x11 .x12 (c.g j) ∧
      t.getReg .x13=packHdr0 0 KIND_BGS_GUARD c.r j c.d 0 0∧t.getReg .x14=W c.w1∧t.getReg .x15=W 0 ∧
      t.getReg .x17=W (qlx c.r c.d)∧Fr callerClob [] s t:=by
  have hm' : c.st*j≤c.st*c.n:=Nat.mul_le_mul_left _ hj.le
  have h8:=qmr (b:=j) ok.st8;have:=ok.in8;have:=ok.inB;have:=ok.r;have:=ok.d;have:=ok.n
  obtain ⟨a,b,d⟩:=hin j hj
  refine ⟨bCL1.res.toState s,blk bCL1 hc (by decide) hpc ?_, ?_,⟨?_, ?_, ?_⟩, ?_, ?_,rfl, ?_,frR rfl rfl _⟩
  · ev [bCL1.res,rg.x9,IU]
    exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩
  · ev [bCL1.res,rg.x19,rg.x24,qlT (show j < 2 ^ 64 by omega) ok.sib]
    by_cases h : j=c.sib <;> simp [h] <;> rfl
  · ev [bCL1.res,rg.x9];exact a
  · ev [bCL1.res,rg.x9,IU];exact b
  · ev [bCL1.res,rg.x9,rg.x22]
    rw [IU,qmc (f:=c.flag) (qmd _ _)];exact d
  · ev [bCL1.res,rg.x23,rg.x19]
    exact hdr_eq (k:=3) (by decide) (by omega) (by omega) (by omega)
  · ev [bCL1.res,rg.x8]
  · ev [bCL1.res,rg.x22];rfl
theorem qmf (hc : HJ im 0x5a98 ownerCode) {c : CL} (hpc : s.pc=pcO 165) (h26 : s.getReg .x26=W c.cap) :
  ∃ t,Steps im s 2 2 t∧t.pc=pcO 227∧t.getReg .x1 &&& ~~~1#64=pcO 167∧t.getReg .x16=W c.cap ∧
   Fr [.x1, .x16] [] s t :=
 ⟨bCLF.res.toState s,blk bCLF hc (by decide) hpc trivial,rfl,by ev [bCLF.res];decide,by ev [bCLF.res,h26],frR rfl rfl _⟩
theorem qmh (hc : HJ im 0x5a98 ownerCode) {c : CL} (ok : c.Ok) (hpc : s.pc=pcO 152)
  (h26 : s.getReg .x26=W c.cap) (h27 : s.getReg .x27=W c.e) :
  ∃ t,Steps im s 2 2 t∧t.pc=pcO 227∧t.getReg .x1 &&& ~~~1#64=pcO 154∧t.getReg .x16=W (c.cap - c.e) ∧
   Fr [.x1, .x16] [] s t:=by
 have:=ok.e;have:=ok.cap
 exact ⟨bCL2.res.toState s,blk bCL2 hc (by decide) hpc trivial,rfl,by ev [bCL2.res];decide,
  by ev [bCL2.res,h26,h27];exact bv_ofNat_sub (by omega) (by omega),frR rfl rfl _⟩
theorem qmi (hc : HJ im 0x5a98 ownerCode) {c : CL} (ok : c.Ok) {j : Nat} (hj : j < c.n) (hpc : s.pc=pcO 154)
   (rg : c.Regs s j) {nd : Node} (hn : NodeRegs s .x10 .x11 .x12 nd) :
   ∃ t,Steps im s 10 10 t∧t.pc=pcO 227∧t.getReg .x1 &&& ~~~1#64=pcO 164∧NodeRegs t .x10 .x11 .x12 nd ∧
    t.getReg .x13=packHdr0 0 KIND_BGS_GUARD c.r j c.d 0 0∧t.getReg .x14=W c.w1 ∧
    t.getReg .x15=W (c.cap - c.e)∧t.getReg .x16=W c.e∧t.getReg .x17=W (qlx c.r c.d) ∧
    Nd t c.slot nd∧Fr callerClob [(c.slot,c.slot+24)] s t:=by
 have:=ok.e;have:=ok.cap;have:=ok.sl8;have:=ok.slB;have:=ok.r;have:=ok.d;have:=ok.n
 have hm : ∀ x,(bCL3.res.toState s).getMem x=memEval s bCL3.res.st.mem x:=fun _ => rfl
 obtain ⟨nd3,m3⟩:=store3 (t:=bCL3.res.toState s) (a:=c.slot) (nd:=nd) hm (by omega)
   (by ev [rg.x25,IT]) (by ev [rg.x25,IU]) (by ev [rg.x25,IU])
   (by ev [hn.1]) (by ev [hn.2.1]) (by ev [hn.2.2])
 refine ⟨bCL3.res.toState s,blk bCL3 hc (by decide) hpc ?_,rfl,by ev [bCL3.res];decide,⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,nd3,
   ⟨HX rfl s _,m3⟩⟩
 · ev [bCL3.res,rg.x25,IU]
   exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩
 · ev [bCL3.res,hn.1]
 · ev [bCL3.res,hn.2.1]
 · ev [bCL3.res,hn.2.2]
 · ev [bCL3.res,rg.x23,rg.x19]
   exact hdr_eq (k:=3) (by decide) (by omega) (by omega) (by omega)
 · ev [bCL3.res,rg.x8]
 · ev [bCL3.res,rg.x26,rg.x27];exact bv_ofNat_sub (by omega) (by omega)
 · ev [bCL3.res,rg.x27]
 · ev [bCL3.res,rg.x22];rfl
theorem qmj (hc : HJ im 0x5a98 ownerCode) (hpc : s.pc=pcO 164) :
  ∃ t,Steps im s 1 1 t∧t.pc=pcO 167∧Fr [] [] s t :=
 ⟨bCL4.res.toState s,blk bCL4 hc (by decide) hpc trivial,rfl,frR rfl rfl _⟩
theorem qmk (hc : HJ im 0x5a98 ownerCode) {c : CL} (ok : c.Ok) {j : Nat} (hj : j < c.n) (hpc : s.pc=pcO 167)
    (rg : c.Regs s j) {nd : Node} (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t,Steps im s 7 7 t∧t.pc=(if j+1 < c.n then pcO 141 else pcO 174)∧c.Regs t (j+1) ∧
      Nd t (c.out+32*j) nd∧Fr [.x9, .x18, .x19] [(c.out+32*j,c.out+32*j+24)] s t:=by
  have:=ok.out8;have:=ok.outB;have:=ok.n
  have hm : ∀ x,(bCLS.res.toState s).getMem x=memEval s bCLS.res.st.mem x:=fun _ => rfl
  obtain ⟨nd3,m3⟩:=store3 (t:=bCLS.res.toState s) (a:=c.out+32*j) (nd:=nd) hm (by omega)
    (by ev [rg.x18,IT]) (by ev [rg.x18,IU]) (by ev [rg.x18,IU])
    (by ev [hn.1]) (by ev [hn.2.1]) (by ev [hn.2.2])
  have kp : GB [.x9, .x18, .x19] s (bCLS.res.toState s):=HX rfl s _
  refine ⟨bCLS.res.toState s,blk bCLS hc (by decide) hpc ?_, ?_, ?_,nd3,⟨kp,m3⟩⟩
  · ev [bCLS.res,rg.x18,IU]
    exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩
  · ev [bCLS.res,rg.x19,rg.x20,IU,qlT (show j+1 < 2 ^ 64 by omega) (show c.n < 2 ^ 64 by omega)]
    by_cases h : j+1=c.n
    · simp [h]
    · have : j+1 < c.n:=by omega
      simp [h,this]
  · refine ⟨(kp _ (by decide)).trans rg.x8, ?_, ?_, ?_,(kp _ (by decide)).trans rg.x20,
      (kp _ (by decide)).trans rg.x21,(kp _ (by decide)).trans rg.x22,(kp _ (by decide)).trans rg.x23,
      (kp _ (by decide)).trans rg.x24,(kp _ (by decide)).trans rg.x25,(kp _ (by decide)).trans rg.x26,
      (kp _ (by decide)).trans rg.x27⟩
    · ev [bCLS.res,rg.x9,rg.x21,IU];congr 1;rw [Nat.mul_succ];omega
    · ev [bCLS.res,rg.x18,IU];congr 1
    · ev [bCLS.res,rg.x19,IU]
theorem Arr.push {A n : Nat} {g : Nat→Node} {nd : Node} {rs : List (Nat × Nat)}
    (h : Arr s A n g) (hA : A+32*(n+1)≤2 ^ 64) (hnd : Nd t (A+32*n) nd)
    (hm : GR rs s t) (hr : ∀ r ∈ rs,A+32*n≤r.1∨r.2≤A) :
    Arr t A (n+1) fun j => if j < n then g j else if j=n then nd else 0:=by
  intro j hj;dsimp only
  by_cases hlt : j < n
  · rw [if_pos hlt]
    exact (h j hlt).frame hm (by omega) fun r h' => by have:=hr r h';omega
  · obtain rfl : j=n:=by omega
    rw [if_neg hlt,if_pos rfl];exact hnd
theorem Sub.refl (rs : List (Nat × Nat)) : Sub rs rs:=fun r h => ⟨r,h,le_rfl,le_rfl⟩
theorem qmo (hc : HJ im 0x5a98 ownerCode) {c : CL} (ok : c.Ok) {s0 u : F7} {j : Nat}
    {as : List (Node × Node)} (hj : j < c.n) (hl : as.length=j) (hin : InAt s0 c) (hI : c.Inv s0 j as u) :
    Run im u (ftsChainSaveM c.U c.pos c.r c.ow c.d j c.e (c.g j)) (83+21*c.cap) c.cap
      fun t b => c.Inv s0 (j+1) (as ++ [b]) t:=by
  have hupc : u.pc=pcO 141:=by rw [hI.pc,if_pos hj]
  have hcap:=ok.cap;have he:=ok.e;have hout:=ok.outB;have hbo:=ok.hbo
  have hos:=ok.os;have hbs:=ok.hbs;have hsl:=ok.slB
  obtain ⟨t1,s1,p1,n1,x13,x14,x15,x17,f1⟩:=qme hc ok hj hupc hI.regs (hin.frame ok hI.mem)
  have rg1 : c.Regs t1 j:=hI.regs.keep f1.1 (by decide)
  have hcl_all : ∀ r ∈ callerClob,r ∈ allClob:=by decide
  have hcls_all : ∀ r ∈ [Reg.x9, .x18, .x19],r ∈ allClob:=by decide
  have hhb_sub : Sub [hbR] c.wr:=by simp [Sub,CL.wr]
  have hout_sub : Sub [(c.out+32*j,c.out+32*j+24)] c.wr:=by
    intro r hr;rw [List.mem_singleton.1 hr]
    exact ⟨(c.out,c.out+32*c.n),by simp [CL.wr],by omega,by omega⟩
  have hfinish : ∀ {t5 : F7} {b : Node × Node},
      t5.pc=pcO 167→c.Regs t5 j→NodeRegs t5 .x10 .x11 .x12 b.1 →
      Fr allClob c.wr u t5 →
      Arr t5 c.out j (fun k => (as.getD k (0,0)).1) →
      (c.sib < j+1→Nd t5 c.slot ((as ++ [b]).getD c.sib (0,0)).2) →
      ∃ t6,Steps im t5 7 7 t6∧c.Inv s0 (j+1) (as ++ [b]) t6:=by
    intro t5 b p5 rg5 n5 f5 arr5 ed5
    obtain ⟨t6,s6,p6,rg6,nd6,f6⟩:=qmk hc ok hj p5 rg5 n5
    refine ⟨t6,s6,p6,rg6,hI.keep.trans (f5.1.trans (f6.1.mono hcls_all) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      hI.mem.trans (f5.2.trans (MemEqOutside.sub f6.2 hout_sub)), ?_, ?_⟩
    · have hpush:=arr5.push (by omega) nd6 f6.2 (by intro r hr;rw [List.mem_singleton.1 hr];omega)
      intro k hk;dsimp only
      have:=hpush k hk;dsimp only at this
      rw [getD_push,hl]
      by_cases hlt : k < j
      · rw [if_pos hlt] at this ⊢;exact this
      · obtain rfl : k=j:=by omega
        rw [if_neg hlt,if_pos rfl] at this ⊢;exact this
    · intro hs
      exact (ed5 hs).frame f6.2 (by omega) (by intro r hr;rw [List.mem_singleton.1 hr];omega)
  by_cases hsib : j=c.sib
  · rw [if_pos hsib] at p1
    have hsl_sub : Sub [(c.slot,c.slot+24)] c.wr:=by
      intro r hr;rw [List.mem_singleton.1 hr]
      exact ⟨(c.slot,c.slot+24),by simp [CL.wr,show c.sib < c.n by omega],le_rfl,le_rfl⟩
    obtain ⟨t2,s2,p2,ra2,x16,f2⟩:=qmh hc ok p1 rg1.x26 rg1.x27
    have rg2:=rg1.keep f2.1 (by decide)
    have n2 : NodeRegs t2 .x10 .x11 .x12 (c.g j) :=
      ⟨(f2.1 _ (by decide)).trans n1.1,(f2.1 _ (by decide)).trans n1.2.1,(f2.1 _ (by decide)).trans n1.2.2⟩
    have c1:=chainCall hc p2 ra2 c.pos c.r c.ow c.d j 0 (c.cap - c.e) (c.g j) (by omega) n2
      ((f2.1 _ (by decide)).trans x13) ((f2.1 _ (by decide)).trans x14)
      ((f2.1 _ (by decide)).trans x15) x16 ((f2.1 _ (by decide)).trans x17)
    unfold ftsChainSaveM
    change Run im u (ftsChainM c.pos c.r c.ow c.d j 0 (c.cap - c.e) (c.g j) >>= fun mid =>
        ftsChainM c.pos c.r c.ow c.d j (c.cap - c.e) c.e mid >>= fun fin => pure (fin,mid)) _ _ _
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind c1 (K':=10+(26+21*c.e+(1+7))) (B':=c.e+0)
      fun t3 mid ⟨p3,n3,f3⟩ => ?_))).mono (by omega) (by omega) fun _ _ h => h
    have rg3:=rg2.keep f3.1 (by decide)
    obtain ⟨t4,s4,p4,ra4,n4,y13,y14,y15,y16,y17,nd4,f4⟩:=qmi hc ok hj p3 rg3 n3
    have rg4:=rg3.keep f4.1 (by decide)
    have c2:=chainCall hc p4 ra4 c.pos c.r c.ow c.d j (c.cap - c.e) c.e mid (by omega) n4 y13 y14 y15 y16 y17
    refine Run.steps s4 le_rfl (Run.bind c2 (K':=1+7) (B':=0) fun t5 fin ⟨p5,n5,f5⟩ => ?_)
    obtain ⟨t5',s5',p5',f5'⟩:=qmj hc p5
    have rg5' : c.Regs t5' j:=(rg4.keep f5.1 (by decide)).keep f5'.1 (by decide)
    have n5' : NodeRegs t5' .x10 .x11 .x12 fin :=
      ⟨(f5'.1 _ (by decide)).trans n5.1,(f5'.1 _ (by decide)).trans n5.2.1,(f5'.1 _ (by decide)).trans n5.2.2⟩
    have f15 : Fr allClob c.wr u t5' :=
      ((((f1.weaken hcl_all (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans
        (f3.weaken hcl_all hhb_sub)).trans (f4.weaken hcl_all hsl_sub)).trans
        ((f5.weaken hcl_all hhb_sub).trans (f5'.weaken (by decide) (by simp [Sub])))
    have arr5' : Arr t5' c.out j fun k => (as.getD k (0,0)).1 :=
      (((((hI.arr.frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame
        f3.2 (by omega) (by simp [hbR];omega)).frame f4.2 (by omega) (by simp;omega)).frame
        f5.2 (by omega) (by simp [hbR];omega)).frame f5'.2 (by omega) (by simp)
    have ed5' : c.sib < j+1→Nd t5' c.slot ((as ++ [(fin,mid)]).getD c.sib (0,0)).2:=fun _ => by
      rw [getD_push,hl,if_neg (by omega),if_pos hsib.symm]
      exact (nd4.frame f5.2 (by omega) (by simp [hbR];omega)).frame f5'.2 (by omega) (by simp)
    obtain ⟨t6,s6,inv6⟩:=hfinish p5' rg5' n5' f15 arr5' ed5'
    exact Run.steps s5' le_rfl (Run.steps s6 le_rfl (Run.ret inv6))
  · rw [if_neg hsib] at p1
    obtain ⟨t2,s2,p2,ra2,x16,f2⟩:=qmf hc p1 rg1.x26
    have rg2:=rg1.keep f2.1 (by decide)
    have n2 : NodeRegs t2 .x10 .x11 .x12 (c.g j) :=
      ⟨(f2.1 _ (by decide)).trans n1.1,(f2.1 _ (by decide)).trans n1.2.1,(f2.1 _ (by decide)).trans n1.2.2⟩
    have cf:=qlZ ok.e (chainCall hc p2 ra2 c.pos c.r c.ow c.d j 0 c.cap (c.g j) (by omega) n2
      ((f2.1 _ (by decide)).trans x13) ((f2.1 _ (by decide)).trans x14)
      ((f2.1 _ (by decide)).trans x15) x16 ((f2.1 _ (by decide)).trans x17))
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.andThen (c:=7) cf fun t3 b ⟨p3,n3,f3⟩ => ?_))).mono
      (by omega) le_rfl fun _ _ h => h
    have rg3:=rg2.keep f3.1 (by decide)
    have f13 : Fr allClob c.wr u t3 :=
      ((f1.weaken hcl_all (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans (f3.weaken hcl_all hhb_sub)
    have arr3 : Arr t3 c.out j fun k => (as.getD k (0,0)).1 :=
      ((hI.arr.frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame f3.2 (by omega) (by simp [hbR];omega)
    have ed3 : c.sib < j+1→Nd t3 c.slot ((as ++ [b]).getD c.sib (0,0)).2:=fun hs => by
      have hlt : c.sib < j:=by omega
      rw [getD_push,hl,if_pos hlt]
      exact (((hI.edge hlt).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame f3.2 (by omega) (by simp [hbR];omega)
    obtain ⟨t4,s4,inv4⟩:=hfinish p3 rg3 n3 f13 arr3 ed3
    exact ⟨t4,7,le_rfl,s4,inv4⟩
theorem ql1 (hc : HJ im 0x5a98 ownerCode) {c : CL} (ok : c.Ok) (hn : 0 < c.n) (hpc : s.pc=pcO 141)
  (rg : c.Regs s 0) (hin : InAt s c) :
  Run im s (seqM (fun j => ftsChainSaveM c.U c.pos c.r c.ow c.d j c.e (c.g j)) c.n 0)
   (c.n*(83+21*c.cap)) (c.n*c.cap) fun t as =>
    as.length=c.n∧t.pc=pcO 174∧c.Regs t c.n∧Fr allClob c.wr s t ∧
    Arr t c.out c.n (fun j => (as.getD j (0,0)).1) ∧
    (c.sib < c.n→Nd t c.slot (as.getD c.sib (0,0)).2):=by
 refine (Run.seq (Inv:=c.Inv s) (fun j as u hj hl hI => qmo hc ok hj hl hin hI)
  ⟨by rw [if_pos hn];exact hpc,rg,fun _ _ => rfl,fun _ _ => rfl,
   fun _ h => absurd h (by omega),fun h => absurd h (by omega)⟩).mono le_rfl le_rfl ?_
 rintro t as ⟨hl,hI⟩
 exact ⟨hl,by simpa using hI.pc,hI.regs,⟨hI.keep,hI.mem⟩,hI.arr,hI.edge⟩
theorem qlF (n : Nat) : ED n &&& 511#64=ED (n % 512):=by
 apply IS
 rw [BitVec.toNat_and,IZ,IZ,Nat.and_two_pow_sub_one_eq_mod _ 9,
  Nat.mod_mod_of_dvd _ (show 2 ^ 9 ∣ 2 ^ 64 by decide)]
 exact (Nat.mod_eq_of_lt (by omega)).symm
theorem qma (n : Nat) : ED n &&& 7#64=ED (n % 8):=by
 apply IS
 rw [BitVec.toNat_and,IZ,IZ,Nat.and_two_pow_sub_one_eq_mod _ 3,
  Nat.mod_mod_of_dvd _ (show 2 ^ 3 ∣ 2 ^ 64 by decide)]
 exact (Nat.mod_eq_of_lt (by omega)).symm
theorem qmp (hc : HJ im 0x5a98 ownerCode) {U pos ow src x : Nat} {tops : List (Node × Node)}
    (hu : U=16∨U=32∨U=64) (how : ow < U) (hx : x < 16)
    (hsrc : src=0xa0000∨src=0xa8000) (htlen : tops.length=nOwners U 1) (htops : TopsAt s src tops)
    (hpc : s.pc=pcO 78) (h8 : s.getReg .x8=W (bgsWord1 pos 0 ow)) (h9 : s.getReg .x9=W src)
    (h18 : s.getReg .x18=W (16*ow)) (h19 : s.getReg .x19=W x) (h20 : s.getReg .x20=W (0x5c400+32*x)) :
    Run im s (hQuery (wireBgsMerge pos 0 ow x (tops.getD (child 0 ow x) 0).1 (tops.getD (child 0 ow x) 0).2) >>= fun ans => pure (chainNodeOf ans,(0 : Node)))
      58 1 fun t b =>
        t.pc=(if x+1 < 16 then pcO 78 else pcO 101) ∧
        t.getReg .x8=W (bgsWord1 pos 0 ow)∧t.getReg .x9=W src∧t.getReg .x18=W (16*ow) ∧
        t.getReg .x19=W (x+1)∧t.getReg .x20=W (0x5c400+32*(x+1)) ∧
        Nd t (0x5c400+32*x) b.1∧Fr allClob [hbR,(0x5c400+32*x,0x5c400+32*x+24)] s t:=by
  have hch : child 0 ow x < tops.length:=by
    rw [htlen];simp only [child,roundL,nOwners,show (0 : Nat) < 2 by decide,show (1 : Nat)≠0 by decide,ite_true,ite_false]
    rcases hu with rfl | rfl | rfl <;> omega
  have hchB : child 0 ow x < 512:=by unfold child;omega
  have haddr : ((s.getReg .x18+s.getReg .x19 &&& 511#64) <<< (6 : Nat))+s.getReg .x9 =
      W (src+64*child 0 ow x):=by
    rw [h18,h19,h9,IU,qlF,shl_nat,IU]
    congr 1;unfold child roundL;simp only [show (0 : Nat) < 2 by decide,if_true];omega
  obtain ⟨ndL,ndR⟩:=htops (child 0 ow x) hch
  rw [qlE] at ndL ndR
  have hs1 : Steps im s 14 14 (bML1.res.toState s):=blk bML1 hc (by decide) hpc (by
    ev [bML1.res,show (6#64).toNat % 64=6 from rfl,haddr,IU]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let t1:=bML1.res.toState s
  have f1 : Fr callerClob [] s t1:=frR rfl rfl _
  have p1 : t1.pc=pcO 272:=rfl
  have ra1 : t1.getReg .x1 &&& ~~~1#64=pcO 92:=by ev [t1,bML1.res];decide
  have a0_1 : t1.getReg .x10=packHdr0 0 KIND_BGS_LEAF 0 x 0 0 0:=by
    ev [t1,bML1.res,h19,shl_nat,IU]
    unfold KIND_BGS_LEAF packHdr0
    rw [Nat.mod_eq_of_lt (show x < 4096 by omega)]
    congr 1;omega
  have a1_1 : t1.getReg .x11=W (bgsWord1 pos 0 ow):=by ev [t1,bML1.res,h8]
  have na1 : NodeRegs t1 .x12 .x13 .x14 (tops.getD (child 0 ow x) 0).1:=by
    refine ⟨?_, ?_, ?_⟩
    · ev [t1,bML1.res,show (6#64).toNat % 64=6 from rfl,haddr];exact ndL.1
    · ev [t1,bML1.res,show (6#64).toNat % 64=6 from rfl,haddr,IU];exact ndL.2.1
    · ev [t1,bML1.res,show (6#64).toNat % 64=6 from rfl,haddr,IU];exact ndL.2.2
  have nb1 : NodeRegs t1 .x15 .x16 .x17 (tops.getD (child 0 ow x) 0).2:=by
    refine ⟨?_, ?_, ?_⟩
    · ev [t1,bML1.res,show (6#64).toNat % 64=6 from rfl,haddr,IU];exact ndR.1
    · ev [t1,bML1.res,show (6#64).toNat % 64=6 from rfl,haddr,IU]
      rw [show src+64*child 0 ow x+40=src+64*child 0 ow x+32+8 by omega];exact ndR.2.1
    · ev [t1,bML1.res,show (6#64).toNat % 64=6 from rfl,haddr,IU]
      rw [show src+64*child 0 ow x+48=src+64*child 0 ow x+32+16 by omega];exact ndR.2.2
  have hcl_all : ∀ r ∈ callerClob,r ∈ allClob:=by decide
  change Run im s (hQuery (wireCircuit 1 le_rfl KIND_BGS_LEAF 0 (bgsWord1 pos 0 ow) x 0 0
    [(tops.getD (child 0 ow x) 0).1,(tops.getD (child 0 ow x) 0).2]) >>= fun ans => pure (chainNodeOf ans,(0 : Node))) 58 1 _
  have hm:=mergeCall hc p1 ra1 KIND_BGS_LEAF 0 (bgsWord1 pos 0 ow) x 0 _ _ a0_1 a1_1 na1 nb1
  refine (Run.steps hs1 le_rfl (Run.bind hm (K':=2+15+7) (B':=0) fun t2 ans ⟨p2,hout2,f2⟩ => ?_)).mono
    (by omega) (by omega) fun _ _ h => h
  have hs2 : Steps im t2 2 2 (bML2.res.toState t2):=blk bML2 hc (by decide) p2 trivial
  let t3:=bML2.res.toState t2
  have f3 : Fr callerClob [] t2 t3:=frR rfl rfl _
  have ra3 : t3.getReg .x1 &&& ~~~1#64=pcO 94:=by ev [t3,bML2.res];decide
  obtain ⟨t4,s4,p4,n4,f4⟩:=ql9 hc (rfl : t3.pc=pcO 292) ra3 rfl fun i hi => (f3.2 _ (by simp)).trans (hout2 i hi)
  have h19_4 : t4.getReg .x19=W x:=by
    rw [f4.1 _ (by decide),f3.1 _ (by decide),f2.1 _ (by decide),f1.1 _ (by decide)];exact h19
  have h20_4 : t4.getReg .x20=W (0x5c400+32*x):=by
    rw [f4.1 _ (by decide),f3.1 _ (by decide),f2.1 _ (by decide),f1.1 _ (by decide)];exact h20
  have hs5 : Steps im t4 7 7 (bML3.res.toState t4):=blk bML3 hc (by decide) p4 (by
    ev [bML3.res,h20_4,IU]
    exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩)
  let t5:=bML3.res.toState t4
  obtain ⟨nd5,m5⟩:=store3 (s:=t4) (t:=t5) (a:=0x5c400+32*x) (nd:=chainNodeOf ans) (fun _ => rfl) (by omega)
    (by ev [h20_4,IT]) (by ev [h20_4,IU]) (by ev [h20_4,IU])
    (by ev [n4.1]) (by ev [n4.2.1]) (by ev [n4.2.2])
  have f5 : Fr [.x6, .x19, .x20] [(0x5c400+32*x,0x5c400+32*x+24)] t4 t5:=⟨HX rfl t4 _,m5⟩
  have fAll : Fr allClob [hbR,(0x5c400+32*x,0x5c400+32*x+24)] s t5 :=
    (((f1.weaken hcl_all (by simp [Sub])).trans (f2.weaken hcl_all (by simp [Sub]))).trans
      ((f3.weaken hcl_all (by simp [Sub])).trans (f4.weaken hcl_all (by simp [Sub])))).trans
      (f5.weaken (by decide) (by simp [Sub]))
  refine (Run.steps hs2 le_rfl (Run.steps s4 (by decide) (Run.steps hs5 le_rfl (Run.ret ⟨?_, ?_, ?_, ?_, ?_, ?_,nd5,fAll⟩)))).mono
    (by omega) le_rfl fun _ _ h => h
  · ev [t5,bML3.res,h19_4,IU,qlT (show x+1 < 2 ^ 64 by omega) (by decide : 16 < 2 ^ 64)]
    by_cases h : x+1=16
    · simp [h]
    · have : x+1 < 16:=by omega
      simp [h,this]
  · rw [f5.1 _ (by decide),f4.1 _ (by decide),f3.1 _ (by decide),f2.1 _ (by decide),f1.1 _ (by decide)];exact h8
  · rw [f5.1 _ (by decide),f4.1 _ (by decide),f3.1 _ (by decide),f2.1 _ (by decide),f1.1 _ (by decide)];exact h9
  · rw [f5.1 _ (by decide),f4.1 _ (by decide),f3.1 _ (by decide),f2.1 _ (by decide),f1.1 _ (by decide)];exact h18
  · ev [t5,bML3.res,h19_4,IU]
  · ev [t5,bML3.res,h20_4,IU];congr 1
theorem qml (hc : HJ im 0x5a98 ownerCode) {U pos ow src : Nat} {tops : List (Node × Node)}
    (hu : U=16∨U=32∨U=64) (how : ow < U)
    (hsrc : src=0xa0000∨src=0xa8000) (htlen : tops.length=nOwners U 1) (htops : TopsAt s src tops)
    (hpc : s.pc=pcO 78) (h8 : s.getReg .x8=W (bgsWord1 pos 0 ow)) (h9 : s.getReg .x9=W src)
    (h18 : s.getReg .x18=W (16*ow)) (h19 : s.getReg .x19=W 0) (h20 : s.getReg .x20=W 0x5c400) :
    Run im s (seqM (fun x => hQuery (wireBgsMerge pos 0 ow x (tops.getD (child 0 ow x) 0).1 (tops.getD (child 0 ow x) 0).2) >>= fun ans => pure (chainNodeOf ans,(0 : Node))) 16 0)
      (16*58+1) 16 fun t lv =>
        lv.length=16∧t.pc=pcO 102∧t.getReg .x8=W (bgsWord1 pos 0 ow) ∧
        Arr t 0x5c400 16 (fun j => (lv.getD j (0,0)).1)∧Fr allClob [hbR,(0x5c400,0x5c600)] s t:=by
  let Inv : Nat→List (Node × Node)→F7→Prop:=fun x as u =>
    u.pc=(if x < 16 then pcO 78 else pcO 101)∧u.getReg .x8=W (bgsWord1 pos 0 ow) ∧
    u.getReg .x9=W src∧u.getReg .x18=W (16*ow)∧u.getReg .x19=W x ∧
    u.getReg .x20=W (0x5c400+32*x)∧Arr u 0x5c400 x (fun j => (as.getD j (0,0)).1) ∧
    Fr allClob [hbR,(0x5c400,0x5c600)] s u
  have hloop:=Run.seq (f:=fun x => hQuery (wireBgsMerge pos 0 ow x (tops.getD (child 0 ow x) 0).1 (tops.getD (child 0 ow x) 0).2) >>= fun ans => pure (chainNodeOf ans,(0 : Node)))
    (n:=16) (Inv:=Inv) (K:=58) (B:=1) (fun x as u hx hl hI => by
    obtain ⟨pu,r8,r9,r18,r19,r20,arr,fu⟩:=hI
    rw [if_pos hx] at pu
    have ht' : TopsAt u src tops:=tops_frame fu.2 (by omega)
      (by rw [htlen];unfold nOwners;rcases hu with rfl | rfl | rfl <;> decide)
      (by intro n h1 h2 r hr;simp [hbR] at hr;rcases hr with rfl | rfl <;> omega) htops
    refine (qmp hc hu how hx hsrc htlen ht' pu r8 r9 r18 r19 r20).mono le_rfl le_rfl ?_
    rintro t b ⟨pt,t8,t9,t18,t19,t20,nd,ft⟩
    have hsub : Sub [hbR,(0x5c400+32*x,0x5c400+32*x+24)] [hbR,(0x5c400,0x5c600)]:=by
      intro r hr;simp at hr;rcases hr with rfl | rfl
      · exact ⟨hbR,by simp,le_rfl,le_rfl⟩
      · exact ⟨(0x5c400,0x5c600),by simp,by omega,by omega⟩
    have hpush:=arr.push (by omega) nd ft.2 (by intro r hr;simp [hbR] at hr;rcases hr with rfl | rfl <;> omega)
    refine ⟨pt,t8,t9,t18,t19,t20,fun k hk => ?_,fu.trans (ft.weaken (fun _ h => h) hsub)⟩
    dsimp only;have:=hpush k hk;dsimp only at this;rw [getD_push,hl]
    by_cases hlt : k < x
    · rw [if_pos hlt] at this ⊢;exact this
    · obtain rfl : k=x:=by omega
      rw [if_neg hlt,if_pos rfl] at this ⊢;exact this)
    ⟨hpc,h8,h9,h18,h19,h20,fun _ h => absurd h (by omega),Fr.refl _ _ _⟩
  refine (Run.andThen (c:=1) hloop fun t lv ⟨hl,pt,r8,_,_,_,_,arr,ft⟩ => ?_).mono
    le_rfl (by omega) fun _ _ h => h
  rw [if_neg (by decide)] at pt
  refine ⟨bML4.res.toState t,1,le_rfl,blk bML4 hc (by decide) pt trivial,hl,rfl,r8,arr,ft.trans (frR rfl rfl _)⟩
theorem qmq (hc : HJ im 0x5a98 ownerCode) {pos r ow d p : Nat} {ends : List Node}
    (hr : 1≤r) (hr15 : r < 15) (hd : d < 4) (hp : p < 2 ^ d) (harr : Arr s 0x5c200 (2 ^ (d+1)) fun j => ends.getD j 0)
    (hpc : s.pc=pcO 189) (h8 : s.getReg .x8=W (bgsWord1 pos 0 ow))
    (h9 : s.getReg .x9=W (0x5c200+64*p)) (h18 : s.getReg .x18=W (0x5c400+32*p))
    (h19 : s.getReg .x19=W p) (h20 : s.getReg .x20=W (2 ^ d))
    (h23 : s.getReg .x23=W (0x500+r*4096+d*2 ^ 28)) :
    Run im s (ftsNodeM pos r ow d p 0 (ends.getD (2*p) 0) (ends.getD (2*p+1) 0)) 54 1 fun t b =>
      t.pc=(if p+1 < 2 ^ d then pcO 189 else pcO 208) ∧
      t.getReg .x8=W (bgsWord1 pos 0 ow)∧t.getReg .x9=W (0x5c200+64*(p+1)) ∧
      t.getReg .x18=W (0x5c400+32*(p+1))∧t.getReg .x19=W (p+1) ∧
      t.getReg .x20=W (2 ^ d)∧t.getReg .x23=W (0x500+r*4096+d*2 ^ 28) ∧
      Nd t (0x5c400+32*p) b∧Fr allClob [hbR,(0x5c400+32*p,0x5c400+32*p+24)] s t:=by
  have h2d : 2 ^ d≤8:=by interval_cases d <;> decide
  have h2p : 2*p+1 < 2 ^ (d+1):=by rw [pow_succ];omega
  have ndL:=harr (2*p) (by omega)
  have ndR:=harr (2*p+1) h2p
  have hs1 : Steps im s 10 10 (bNL1.res.toState s):=blk bNL1 hc (by decide) hpc (by
    ev [bNL1.res,h9,IU]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let t1:=bNL1.res.toState s
  have f1 : Fr callerClob [] s t1:=frR rfl rfl _
  have ra1 : t1.getReg .x1 &&& ~~~1#64=pcO 199:=by ev [t1,bNL1.res];decide
  have a0_1 : t1.getReg .x10=packHdr0 0 KIND_BGS_NODE r p d 0 0:=by
    ev [t1,bNL1.res,h23,h19]
    exact hdr_eq (k:=5) (by decide) (by omega) (by omega) (by omega)
  have a1_1 : t1.getReg .x11=W (bgsWord1 pos 0 ow):=by ev [t1,bNL1.res,h8]
  have na1 : NodeRegs t1 .x12 .x13 .x14 (ends.getD (2*p) 0):=by
    refine ⟨?_, ?_, ?_⟩
    · ev [t1,bNL1.res,h9];rw [show 0x5c200+64*p=0x5c200+32*(2*p) by omega];exact ndL.1
    · ev [t1,bNL1.res,h9,IU];rw [show 0x5c200+64*p+8=0x5c200+32*(2*p)+8 by omega];exact ndL.2.1
    · ev [t1,bNL1.res,h9,IU];rw [show 0x5c200+64*p+16=0x5c200+32*(2*p)+16 by omega];exact ndL.2.2
  have nb1 : NodeRegs t1 .x15 .x16 .x17 (ends.getD (2*p+1) 0):=by
    refine ⟨?_, ?_, ?_⟩
    · ev [t1,bNL1.res,h9,IU];rw [show 0x5c200+64*p+32=0x5c200+32*(2*p+1) by omega];exact ndR.1
    · ev [t1,bNL1.res,h9,IU];rw [show 0x5c200+64*p+40=0x5c200+32*(2*p+1)+8 by omega];exact ndR.2.1
    · ev [t1,bNL1.res,h9,IU];rw [show 0x5c200+64*p+48=0x5c200+32*(2*p+1)+16 by omega];exact ndR.2.2
  have hcl_all : ∀ r ∈ callerClob,r ∈ allClob:=by decide
  unfold ftsNodeM
  rw [if_neg (by omega)]
  change Run im s (hQuery (wireCircuit 1 le_rfl KIND_BGS_NODE r (bgsWord1 pos 0 ow) p d 0
    [ends.getD (2*p) 0,ends.getD (2*p+1) 0]) >>= fun ans => pure (chainNodeOf ans)) 54 1 _
  have hm:=mergeCall hc (rfl : t1.pc=pcO 272) ra1 KIND_BGS_NODE r (bgsWord1 pos 0 ow) p d _ _ a0_1 a1_1 na1 nb1
  refine (Run.steps hs1 le_rfl (Run.bind hm (K':=2+15+7) (B':=0) fun t2 ans ⟨p2,hout2,f2⟩ => ?_)).mono
    (by omega) (by omega) fun _ _ h => h
  have hs2 : Steps im t2 2 2 (bNL2.res.toState t2):=blk bNL2 hc (by decide) p2 trivial
  let t3:=bNL2.res.toState t2
  have f3 : Fr callerClob [] t2 t3:=frR rfl rfl _
  have ra3 : t3.getReg .x1 &&& ~~~1#64=pcO 201:=by ev [t3,bNL2.res];decide
  obtain ⟨t4,s4,p4,n4,f4⟩:=ql9 hc (rfl : t3.pc=pcO 292) ra3 rfl fun i hi => (f3.2 _ (by simp)).trans (hout2 i hi)
  have keep4 : ∀ reg,reg ∉ callerClob→t4.getReg reg=s.getReg reg:=fun reg hreg => by
    rw [f4.1 reg hreg,f3.1 reg hreg,f2.1 reg hreg,f1.1 reg hreg]
  have h9_4:=(keep4 .x9 (by decide)).trans h9
  have h18_4:=(keep4 .x18 (by decide)).trans h18
  have h19_4:=(keep4 .x19 (by decide)).trans h19
  have h20_4:=(keep4 .x20 (by decide)).trans h20
  have hs5 : Steps im t4 7 7 (bNL3.res.toState t4):=blk bNL3 hc (by decide) p4 (by
    ev [bNL3.res,h18_4,IU]
    exact ⟨av8 (by omega) (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩)
  let t5:=bNL3.res.toState t4
  obtain ⟨nd5,m5⟩:=store3 (s:=t4) (t:=t5) (a:=0x5c400+32*p) (nd:=chainNodeOf ans) (fun _ => rfl) (by omega)
    (by ev [h18_4,IT]) (by ev [h18_4,IU]) (by ev [h18_4,IU])
    (by ev [n4.1]) (by ev [n4.2.1]) (by ev [n4.2.2])
  have f5 : Fr [.x9, .x18, .x19] [(0x5c400+32*p,0x5c400+32*p+24)] t4 t5:=⟨HX rfl t4 _,m5⟩
  have fAll : Fr allClob [hbR,(0x5c400+32*p,0x5c400+32*p+24)] s t5 :=
    (((f1.weaken hcl_all (by simp [Sub])).trans (f2.weaken hcl_all (by simp [Sub]))).trans
      ((f3.weaken hcl_all (by simp [Sub])).trans (f4.weaken hcl_all (by simp [Sub])))).trans
      (f5.weaken (by decide) (by simp [Sub]))
  refine (Run.steps hs2 le_rfl (Run.steps s4 (by decide) (Run.steps hs5 le_rfl (Run.ret ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,nd5,fAll⟩)))).mono
    (by omega) le_rfl fun _ _ h => h
  · ev [t5,bNL3.res,h19_4,h20_4,IU,qlT (show p+1 < 2 ^ 64 by omega) (show 2 ^ d < 2 ^ 64 by omega)]
    by_cases h : p+1=2 ^ d
    · simp [h]
    · have : p+1 < 2 ^ d:=by omega
      simp [h,this]
  · exact (f5.1 _ (by decide)).trans ((keep4 .x8 (by decide)).trans h8)
  · ev [t5,bNL3.res,h9_4,IU];congr 1
  · ev [t5,bNL3.res,h18_4,IU];congr 1
  · ev [t5,bNL3.res,h19_4,IU]
  · exact (f5.1 _ (by decide)).trans h20_4
  · exact (f5.1 _ (by decide)).trans ((keep4 .x23 (by decide)).trans h23)
theorem qmm (hc : HJ im 0x5a98 ownerCode) {pos r ow d : Nat} {ends : List Node}
    (hr : 1≤r) (hr15 : r < 15) (hd : 1≤d) (hd4 : d < 4)
    (harr : Arr s 0x5c200 (2 ^ (d+1)) fun j => ends.getD j 0)
    (hpc : s.pc=pcO 189) (h8 : s.getReg .x8=W (bgsWord1 pos 0 ow))
    (h9 : s.getReg .x9=W 0x5c200) (h18 : s.getReg .x18=W 0x5c400)
    (h19 : s.getReg .x19=W 0) (h20 : s.getReg .x20=W (2 ^ d))
    (h23 : s.getReg .x23=W (0x500+r*4096+d*2 ^ 28))
    (hmd : s.getMem 0x4530#64=W d) :
    Run im s (seqM (fun p => ftsNodeM pos r ow d p 0 (ends.getD (2*p) 0) (ends.getD (2*p+1) 0)) (2 ^ d) 0)
      (2 ^ d*54+5) (2 ^ d) fun t nxt =>
        nxt.length=2 ^ d∧t.pc=pcO 102∧t.getReg .x8=W (bgsWord1 pos 0 ow) ∧
        t.getMem 0x4530#64=W (d - 1)∧Arr t 0x5c400 (2 ^ d) (fun p => nxt.getD p 0) ∧
        Fr allClob [hbR,(0x4530,0x4538),(0x5c400,0x5c600)] s t:=by
  have h2d : 2 ^ d≤8:=by interval_cases d <;> decide
  have h2d0 : 0 < 2 ^ d:=Nat.two_pow_pos d
  let Inv : Nat→List Node→F7→Prop:=fun p as u =>
    u.pc=(if p < 2 ^ d then pcO 189 else pcO 208)∧u.getReg .x8=W (bgsWord1 pos 0 ow) ∧
    u.getReg .x9=W (0x5c200+64*p)∧u.getReg .x18=W (0x5c400+32*p) ∧
    u.getReg .x19=W p∧u.getReg .x20=W (2 ^ d) ∧
    u.getReg .x23=W (0x500+r*4096+d*2 ^ 28) ∧
    Arr u 0x5c400 p (fun k => as.getD k 0)∧Fr allClob [hbR,(0x5c400,0x5c600)] s u
  have hloop:=Run.seq (f:=fun p => ftsNodeM pos r ow d p 0 (ends.getD (2*p) 0) (ends.getD (2*p+1) 0))
    (n:=2 ^ d) (Inv:=Inv) (K:=54) (B:=1) (fun p as u hp hl hI => by
    obtain ⟨pu,r8,r9,r18,r19,r20,r23,arr,fu⟩:=hI
    rw [if_pos hp] at pu
    have harr' : Arr u 0x5c200 (2 ^ (d+1)) fun j => ends.getD j 0 :=
      harr.frame fu.2 (by rw [pow_succ];omega) (by intro x hx;simp [hbR] at hx;rcases hx with rfl | rfl <;> (rw [pow_succ];omega))
    refine (qmq hc hr hr15 hd4 hp harr' pu r8 r9 r18 r19 r20 r23).mono le_rfl le_rfl ?_
    rintro t b ⟨pt,t8,t9,t18,t19,t20,t23,nd,ft⟩
    have hsub : Sub [hbR,(0x5c400+32*p,0x5c400+32*p+24)] [hbR,(0x5c400,0x5c600)]:=by
      intro x hx;simp at hx;rcases hx with rfl | rfl
      · exact ⟨hbR,by simp,le_rfl,le_rfl⟩
      · exact ⟨(0x5c400,0x5c600),by simp,by omega,by omega⟩
    have hpush:=arr.push (by omega) nd ft.2 (by intro x hx;simp [hbR] at hx;rcases hx with rfl | rfl <;> omega)
    refine ⟨pt,t8,t9,t18,t19,t20,t23,fun k hk => ?_,fu.trans (ft.weaken (fun _ h => h) hsub)⟩
    dsimp only;have:=hpush k hk;dsimp only at this;rw [getD_push,hl]
    by_cases hlt : k < p
    · rw [if_pos hlt] at this ⊢;exact this
    · obtain rfl : k=p:=by omega
      rw [if_neg hlt,if_pos rfl] at this ⊢;exact this)
    ⟨by rw [if_pos h2d0];exact hpc,h8,h9,h18,h19,h20,h23,fun _ h => absurd h (by omega),Fr.refl _ _ _⟩
  refine (Run.andThen (c:=5) hloop fun t nxt ⟨hl,pt,r8,_,_,_,_,_,arr,ft⟩ => ?_).mono
    le_rfl (by omega) fun _ _ h => h
  rw [if_neg (by omega)] at pt
  have hmd_t : t.getMem 0x4530#64=W d:=(ft.2 0x4530#64 (by simp [hbR])).trans hmd
  have hs4 : Steps im t 5 5 (bNL4.res.toState t):=blk bNL4 hc (by decide) pt trivial
  let t2:=bNL4.res.toState t
  have hm4 : GR [(0x4530,0x4538)] t t2:=by
    intro x hx
    have hne : x≠0x4530#64:=by
      have:=hx _ (List.mem_singleton.mpr rfl);rintro rfl;simp at this
    change (if x=0x4530#64 then _ else t.getMem x)=_
    rw [if_neg hne]
  have f4a : Fr allClob [hbR,(0x4530,0x4538),(0x5c400,0x5c600)] s t :=
    ft.weaken (fun _ h => h) (by intro x hx;simp at hx;rcases hx with rfl | rfl <;> simp)
  have f4b : Fr [.x5, .x6] [(0x4530,0x4538)] t t2:=⟨HX rfl t _,hm4⟩
  have f4 : Fr allClob [hbR,(0x4530,0x4538),(0x5c400,0x5c600)] s t2 :=
    f4a.trans (f4b.weaken (by decide) (by simp [Sub]))
  refine ⟨t2,5,le_rfl,hs4,hl,rfl,(f4b.1 .x8 (by decide)).trans r8, ?_,
    arr.frame hm4 (by omega) (by simp),f4⟩
  change t.getMem 0x4530#64+18446744073709551615#64=W (d - 1)
  rw [hmd_t,show (18446744073709551615#64 : Word) = -1#64 from rfl]
  rw [show W d + -1#64=W d - 1#64 from (BitVec.sub_eq_add_neg _ _).symm]
  exact bv_ofNat_sub hd (by omega)
theorem qlC (U ow r : Nat) (hr : r < 15) :
   Survive.roundCap U ow r % 8=0∧Survive.roundCap U ow r+8≤0x1000000:=by
 by_cases h1 : r=1
 · subst h1
   simp only [Survive.roundCap,Survive.rankCap,Survive.rankBase,show (1 : Nat)≠0 by decide,ite_false,ite_true]
   split_ifs <;> decide
 · simp only [Survive.roundCap,if_neg h1,Survive.RO_F_ROUNDS,Survive.RODATA_LO];omega
theorem qlz (w : Word) {d : Nat} (_hd : d < 8) :
    (w >>> (8*d)) &&& 255#64=(extractByte w d).zeroExtend 64:=by
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.zeroExtend,
    BitVec.getLsbD_setWidth,extractByte_getLsbD]
  by_cases h8 : i < 8
  · have h255 : (255#64).getLsbD i=true:=by interval_cases i <;> decide
    simp [h8,h255,hi,Nat.mul_comm 8 d]
  · have h255 : (255#64).getLsbD i=false:=by
      rw [BitVec.getLsbD_ofNat]
      have hlt : 255 < 2 ^ i:=lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_eq_false_of_lt hlt]
    simp [h8,h255]
theorem qlr {s : F7} (hro : Survive.RodataAt s) {U ow r j : Nat} (hr : r < 15) (hj : j < 8) :
  (extractByte (s.getMem (W (Survive.roundCap U ow r))) j).zeroExtend 64=W (Survive.roundField U ow r j):=by
 obtain ⟨h8,hB⟩:=qlC U ow r hr
 have hb:=getByte_aligned_eq s (W (Survive.roundCap U ow r))
  (by rw [HM (by omega)];exact h8) 0 j hj
  (by rw [HM (by omega)];omega)
 simp only [Nat.mul_zero,Nat.zero_add,IT,
  HM (by omega : Survive.roundCap U ow r < 2 ^ 64)] at hb
 rw [← hb]
 exact hro.roundCapByte U ow r j hr hj
theorem qlK {s : F7} (hro : Survive.RodataAt s) {U ow r d : Nat} (hr : r < 15) (hd : d < 4) :
  (s.getMem (W (Survive.roundCap U ow r)) >>> ((W d <<< (3 : Nat)).toNat % 64)) &&& 255#64 =
   W (CodeW.capAt U ow r d):=by
 have hsh : (W d <<< (3 : Nat)).toNat % 64=8*d:=by
  rw [shl_nat,HM (by omega),Nat.mod_eq_of_lt (by omega)];omega
 rw [hsh,qlz _ (by omega)]
 simpa [Survive.roundField,hd] using qlr hro hr (show d < 8 by omega)
theorem qlG {s : F7} (hro : Survive.RodataAt s) {U ow r : Nat} (hr : r < 15) :
  (extractByte (s.getMem (W (Survive.roundCap U ow r))) 7).zeroExtend 64=W (1+ftsEdgeOff r):=by
 simpa [Survive.roundField] using qlr hro hr (by decide : 7 < 8)
theorem qlL (U ow r d : Nat) : CodeW.capAt U ow r d≤17:=by
 unfold CodeW.capAt CodeW.capsAt CodeW.caps
 split_ifs <;> (rcases d with _ | _ | _ | _ | d <;> simp)
theorem qlO (gd : GoodDigest) {r ow d : Nat} (hr : r < 15) (hd : d < (CodeW.capsAt gd.pos.U ow r).length) :
  (ownerDigits gd r ow).getD d 0≤CodeW.capAt gd.pos.U ow r d:=by
 obtain ⟨hl,_,hle⟩:=owner_caps gd r ow hr
 exact hle d (by omega)
theorem qly (U ow r : Nat) (hr : r < 15) :
   roundL r≤(CodeW.capsAt U ow r).length:=by
 by_cases h0 : r=0
 · subst h0;simp [roundL,CodeW.capsAt,CodeW.caps]
 · by_cases h1 : r=1
   · subst h1
     simp only [roundL,CodeW.capsAt,CodeW.caps,show (1 : Nat) < 2 by decide,show (1 : Nat)≠0 by decide,ite_true,ite_false]
     split_ifs <;> decide
   · by_cases h14 : r < 14
     · simp [roundL,CodeW.capsAt,CodeW.caps,h0,h1,h14,show ¬ r < 2 by omega]
     · simp [roundL,CodeW.capsAt,CodeW.caps,h0,h1,h14,show ¬ r < 2 by omega]
def sibOf (act : Bool) (r d lf : Nat) : Nat :=
 if act then (lf / 2 ^ (roundL r - 1 - d)) ^^^ 1 else (2 ^ 64 - 1) / 2 ^ (roundL r - 1 - d) ^^^ 1
theorem qlP (act : Bool) (r d lf : Nat) (hlf : lf < 2 ^ 64) : sibOf act r d lf < 2 ^ 64:=by
 unfold sibOf
 split_ifs
 · exact Nat.xor_lt_two_pow (lt_of_le_of_lt (Nat.div_le_self _ _) hlf) (by decide)
 · exact Nat.xor_lt_two_pow (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)) (by decide)
theorem qlB {r d lf : Nat} (hd : d < roundL r) (hlf : lf < 2 ^ roundL r) :
  sibOf true r d lf < 2 ^ (d+1):=by
 simp only [sibOf,ite_true]
 have hq : lf / 2 ^ (roundL r - 1 - d) < 2 ^ (d+1):=by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show d+1+(roundL r - 1 - d)=roundL r by omega]
  exact hlf
 have h1 : 1 < 2 ^ (d+1):=by rw [pow_succ];have:=Nat.two_pow_pos d;omega
 exact Nat.xor_lt_two_pow hq h1
theorem qlQ {r d lf : Nat} (hd : d < roundL r) : 16≤sibOf false r d lf:=by
 have hrl : roundL r≤4:=by unfold roundL;split_ifs <;> omega
 have hsh : roundL r - 1 - d≤3:=by omega
 simp only [sibOf,Bool.false_eq_true,ite_false]
 generalize roundL r - 1 - d=k at hsh ⊢
 interval_cases k <;> decide
theorem qlR {a : Nat} (ha : a < 2 ^ 64) : ED a ^^^ 1#64=ED (a ^^^ 1):=by
 apply IS
 rw [BitVec.toNat_xor,HM ha,HM (by decide : 1 < 2 ^ 64),
  HM (Nat.xor_lt_two_pow ha (by decide))]
theorem qlp {gd : GoodDigest} {r ow src dst : Nat} (hr : r < 15) (how : ow < nOwners gd.pos.U r)
   (hbuf : buffers r src dst) :
   ownerBase dst r ow % 8=0∧0xa0000≤ownerBase dst r ow ∧
   ownerBase dst r ow+64*ownerPairs r=ownerBase dst r (ow+1) ∧
   ownerBase dst r (ow+1)≤dst+0x8000∧dst+0x8000≤0xc8000:=by
 have hrm:=owner_room_at (gd:=gd) (r:=r) (dst:=dst) (i:=ow+1) (by omega)
 have hd : dst=0xa0000∨dst=0xa8000∨dst=0xc0000:=by
   unfold buffers at hbuf;split_ifs at hbuf <;> omega
 refine ⟨?_, ?_, ?_,hrm,by omega⟩
 · unfold ownerBase ownerPairs;split_ifs <;> omega
 · unfold ownerBase;omega
 · unfold ownerBase;rw [Nat.mul_succ,Nat.add_assoc]
theorem qlk (gd : GoodDigest) (r ow : Nat) : (ownerDigits gd r ow).length≤4:=by
 by_cases hr : r < 15
 · rw [(owner_caps gd r ow hr).1];unfold CodeW.capsAt CodeW.caps;split_ifs <;> decide
 · simp [ownerDigits,hr]
theorem qlA (gd : GoodDigest) {r : Nat} (hr : r < 15) : gd.ch.leaf r < 2 ^ roundL r:=by
 unfold CodeW.Choice.leaf;rw [dif_pos hr];exact (gd.ch.lf ⟨r,hr⟩).isLt
structure Env (s : F7) (gd : GoodDigest) (r ow dst d : Nat) : Prop where
 ro : Survive.RodataAt s
 digs : OwnerDigs s gd r ow
 m_r : s.getMem 0x4500#64=W r
 m_cap : s.getMem 0x4508#64=W (Survive.roundCap gd.pos.U ow r)
 m_lf : s.getMem 0x4510#64=(if decide (ow=gd.owner r) then W (gd.ch.leaf r) else -1)
 m_dst : s.getMem 0x4518#64=W (ownerBase dst r ow)
 m_d : s.getMem 0x4530#64=W d
 m_dmax : s.getMem 0x4538#64=W (roundL r - 1)
theorem Env.frame {s t : F7} {gd : GoodDigest} {r ow dst d : Nat} {rs : List (Nat × Nat)}
  (h : Env s gd r ow dst d) (hm : GR rs s t)
  (hro : ∀ n,Survive.RO_FOLD_ODD≤n → ∀ x ∈ rs,n < x.1∨x.2≤n)
  (hdig : ∀ n,0x1240≤n→n < 0x1260 → ∀ x ∈ rs,n < x.1∨x.2≤n)
  (hscr : ∀ n,0x4500≤n→n < 0x4540 → ∀ x ∈ rs,n < x.1∨x.2≤n) :
  Env t gd r ow dst d:=by
 refine ⟨ro_frame hm hro h.ro,fun j hj => ?_,
  (qlh hm (by decide) (hscr 0x4500 (by decide) (by decide))).trans h.m_r,
  (qlh hm (by decide) (hscr 0x4508 (by decide) (by decide))).trans h.m_cap,
  (qlh hm (by decide) (hscr 0x4510 (by decide) (by decide))).trans h.m_lf,
  (qlh hm (by decide) (hscr 0x4518 (by decide) (by decide))).trans h.m_dst,
  (qlh hm (by decide) (hscr 0x4530 (by decide) (by decide))).trans h.m_d,
  (qlh hm (by decide) (hscr 0x4538 (by decide) (by decide))).trans h.m_dmax⟩
 have hlen:=qlk gd r ow
 rw [← h.digs j hj,show ADDR_BGS_DIGS=W 0x1240 from rfl,IU]
 exact qlh hm (by omega) (hdig (0x1240+8*j) (by omega) (by omega))
theorem Env.stepD {s t : F7} {gd : GoodDigest} {r ow dst d d' : Nat} {rs : List (Nat × Nat)}
  (h : Env s gd r ow dst d) (hm : GR rs s t) (hmd : t.getMem 0x4530#64=W d')
  (hro : ∀ n,Survive.RO_FOLD_ODD≤n → ∀ x ∈ rs,n < x.1∨x.2≤n)
  (hdig : ∀ n,0x1240≤n→n < 0x1260 → ∀ x ∈ rs,n < x.1∨x.2≤n)
  (hscr : ∀ n,(0x4500≤n∧n < 0x4520∨0x4538≤n∧n < 0x4540) → ∀ x ∈ rs,n < x.1∨x.2≤n) :
  Env t gd r ow dst d':=by
 refine ⟨ro_frame hm hro h.ro,fun j hj => ?_,
  (qlh hm (by decide) (hscr 0x4500 (by decide))).trans h.m_r,
  (qlh hm (by decide) (hscr 0x4508 (by decide))).trans h.m_cap,
  (qlh hm (by decide) (hscr 0x4510 (by decide))).trans h.m_lf,
  (qlh hm (by decide) (hscr 0x4518 (by decide))).trans h.m_dst,
  hmd,
  (qlh hm (by decide) (hscr 0x4538 (by decide))).trans h.m_dmax⟩
 have hlen:=qlk gd r ow
 rw [← h.digs j hj,show ADDR_BGS_DIGS=W 0x1240 from rfl,IU]
 exact qlh hm (by omega) (hdig (0x1240+8*j) (by omega) (by omega))
def qln (r d dst ow : Nat) : Nat :=
 if d=0∨r=0 then ownerBase dst r ow else 0x5c200
def qlj (gd : GoodDigest) (r ow dst d inp st : Nat) (g : Nat→Node) : CL where
 U:=gd.pos.U
 pos:=gd.pos.nat
 r:=r
 ow:=ow
 d:=d
 ds:=ownerDigits gd r ow
 inp:=inp
 st:=st
 n:=2 ^ (d+1)
 out:=qln r d dst ow
 sib:=sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r)
 slot:=slotA (1+ftsEdgeOff r+d)
 g:=g
theorem ql7 (hc : HJ im 0x5a98 ownerCode) {gd : GoodDigest} {r ow src dst d inp st : Nat} {g : Nat→Node}
   (hr : r < 15) (how : ow < nOwners gd.pos.U r) (hbuf : buffers r src dst)
   (hd : d < roundL r) (hd0 : r=0→d=3)
   (hpc : s.pc=pcO 106) (henv : Env s gd r ow dst d)
   (h8 : s.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow)) (h9 : s.getReg .x9=W inp) (h21 : s.getReg .x21=W st)
   (hin8 : inp % 8=0) (hst8 : st % 8=0) (hinlo : 0x5c400≤ inp) (hinhi : inp+st*2 ^ (d+1)+24≤0x100000)
   (hio : d=0∨r=0→inp+st*2 ^ (d+1)+24≤ownerBase dst r ow∨ownerBase dst r (ow+1)≤ inp) :
   ∃ t k,k≤35∧Steps im s k k t∧t.pc=pcO 141 ∧
     (qlj gd r ow dst d inp st g).Ok∧(qlj gd r ow dst d inp st g).Regs t 0 ∧
     Fr allClob [] s t:=by
 have hrl : roundL r≤4:=by unfold roundL;split_ifs <;> omega
 have hpow_rl : 2 ^ roundL r≤16:=by unfold roundL;split_ifs <;> decide
 have hd4 : d < 4:=by omega
 have h2d : 2 ^ (d+1)≤16:=by interval_cases d <;> decide
 have hfl : qlx r d=0:=by
   unfold qlx;split_ifs with h
   · exfalso;rcases h with ⟨rfl,rfl⟩;simp [roundL] at hd
   · rfl
 obtain ⟨hcap8,hcapB⟩:=qlC gd.pos.U ow r hr
 obtain ⟨hob8,hobLo,hobStep,hobHi,hdstHi⟩:=qlp hr how hbuf
 have hoff:=off_le r hr
 have hlf_lt : gd.ch.leaf r < 2 ^ roundL r:=qlA gd hr
 have hdig_lt : d < (ownerDigits gd r ow).length:=by
   rw [(owner_caps gd r ow hr).1];exact lt_of_lt_of_le hd (qly gd.pos.U ow r hr)
 have hsh8 : (W d <<< (3 : Nat))=W (8*d):=by rw [shl_nat];congr 1;omega
 have hdig_addr : (W d <<< (3 : Nat))+4672#64=W (0x1240+8*d):=by
   rw [hsh8,IU];congr 1;omega
 have hdig_addr2 : (W d <<< (3 : Nat))+4096#64+576#64=W (0x1240+8*d):=by
   rw [hsh8,IU,IU];congr 1;omega
 have hdig_val : s.getMem (W (0x1240+8*d))=W ((ownerDigits gd r ow).getD d 0):=by
   have:=henv.digs d hdig_lt
   rwa [show ADDR_BGS_DIGS=W 0x1240 from rfl,IU] at this
 have hcap_val : (s.getMem (W (Survive.roundCap gd.pos.U ow r)) >>> ((W d <<< (3 : Nat)).toNat % 64)) &&& 255#64 =
     W (CodeW.capAt gd.pos.U ow r d):=qlK henv.ro hr hd4
 have hedge_val : (extractByte (s.getMem (W (Survive.roundCap gd.pos.U ow r))) 7).zeroExtend 64=W (1+ftsEdgeOff r) :=
   qlG henv.ro hr
 have hslot_val : (((extractByte (s.getMem (W (Survive.roundCap gd.pos.U ow r))) 7).zeroExtend 64+W d) <<< (5 : Nat))+8192#64 =
     W (slotA (1+ftsEdgeOff r+d)):=by
   rw [hedge_val,bv_ofNat_add,shl_nat,bv_ofNat_add];unfold slotA;congr 1;omega
 have hsib_val : ((if decide (ow=gd.owner r) then W (gd.ch.leaf r) else -1#64) >>>
     ((W (roundL r - 1) - W d).toNat % 64)) ^^^ 1#64=W (sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r)):=by
   have hsub : (W (roundL r - 1) - W d).toNat % 64=roundL r - 1 - d:=by
     rw [bv_ofNat_sub (by omega) (by omega),HM (by omega),Nat.mod_eq_of_lt (by omega)]
   rw [hsub]
   unfold sibOf
   cases decide (ow=gd.owner r)
   · simp only [Bool.false_eq_true,ite_false]
     rw [show (-1#64 : Word)=W (2 ^ 64 - 1) from rfl,shr_nat _ (by decide),qlR (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))]
   · simp only [ite_true]
     rw [shr_nat _ (by omega),qlR (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
 have hs4_val : (2#64 <<< ((W d).toNat % 64))=W (2 ^ (d+1)):=by
   rw [HM (by omega),Nat.mod_eq_of_lt (by omega),shl_nat]
   congr 1;rw [pow_succ,Nat.mul_comm]
 have hhdr_val : ((W r <<< (12 : Nat))+(W d <<< (28 : Nat)))+768#64=W (0x300+r*4096+d*2 ^ 28):=by
   rw [shl_nat,shl_nat,IU,IU];congr 1;omega
 have hok : (qlj gd r ow dst d inp st g).Ok:=by
   refine ⟨hr,hd4,h2d,qlO gd hr (lt_of_lt_of_le hd (qly _ _ _ hr)),
     qlL _ _ _ _,hin8,hst8,by dsimp [qlj];omega, ?_, ?_,
     by dsimp [qlj];unfold slotA;omega,by dsimp [qlj];unfold slotA;omega,
     by dsimp [qlj];omega, ?_,by dsimp [qlj];unfold slotA;omega, ?_,
     by dsimp [qlj];unfold slotA;right;omega, ?_,
     qlP _ _ _ _ (by omega),bgsWord1_lt _ _ _⟩
   · dsimp [qlj];unfold qln;split_ifs <;> omega
   · dsimp [qlj];unfold qln;split_ifs with hc0
     · rcases hc0 with rfl | rfl
       · have hp1 : ownerPairs r=1:=by
          unfold ownerPairs;split_ifs with h0
          · exfalso;have:=hd0 h0;omega
          · rfl
         omega
       · have h3:=hd0 rfl;subst h3;have : ownerPairs 0=8:=rfl;omega
     · omega
   · dsimp [qlj];unfold qln;split_ifs <;> omega
   · dsimp [qlj];unfold qln;split_ifs with hc0
     · have hio':=hio hc0
       rcases hc0 with rfl | rfl
       · have hp1 : ownerPairs r=1:=by
          unfold ownerPairs;split_ifs with h0
          · exfalso;have:=hd0 h0;omega
          · rfl
         omega
       · have h3:=hd0 rfl;subst h3;have : ownerPairs 0=8:=rfl;omega
     · right;omega
   · dsimp [qlj];unfold qln slotA;split_ifs <;> right <;> omega
 have hs0 : Steps im s 31 31 (bLV0.res.toState s):=blk bLV0 hc (by decide) hpc (by
   ev [bLV0.res,henv.m_d,henv.m_r,henv.m_cap,henv.m_lf,henv.m_dmax,henv.m_dst,
     show (3#64).toNat % 64=3 from rfl,hdig_addr,hdig_addr2,IU]
   exact ⟨by omega,av1 (by omega),av8 (by omega) (by omega),av8 (by omega) (by omega)⟩)
 let t0:=bLV0.res.toState s
 have f0 : Fr allClob [] s t0:=frR rfl rfl _
 have hregs_base : ∀ {u : F7},
     u.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow)→u.getReg .x9=W inp →
     u.getReg .x18=W (qln r d dst ow)→u.getReg .x19=W 0 →
     u.getReg .x20=W (2 ^ (d+1))→u.getReg .x21=W st→u.getReg .x22=W 0 →
     u.getReg .x23=W (0x300+r*4096+d*2 ^ 28) →
     u.getReg .x24=W (sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r)) →
     u.getReg .x25=W (slotA (1+ftsEdgeOff r+d)) →
     u.getReg .x26=W (CodeW.capAt gd.pos.U ow r d) →
     u.getReg .x27=W ((ownerDigits gd r ow).getD d 0) →
     (qlj gd r ow dst d inp st g).Regs u 0:=by
   intro u a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27
   exact ⟨a8,by simpa [qlj] using a9,by simpa [qlj] using a18,a19,a20,a21,
     by simp [qlj,CL.flag,hfl];exact a22,a23,a24,a25,a26,a27⟩
 have t0_8 : t0.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow):=by ev [t0,bLV0.res,h8]
 have t0_9 : t0.getReg .x9=W inp:=by ev [t0,bLV0.res,h9]
 have t0_18 : t0.getReg .x18=W (ownerBase dst r ow):=by ev [t0,bLV0.res,henv.m_dst]
 have t0_19 : t0.getReg .x19=W 0:=rfl
 have t0_20 : t0.getReg .x20=W (2 ^ (d+1)):=by ev [t0,bLV0.res,henv.m_d];exact hs4_val
 have t0_21 : t0.getReg .x21=W st:=by ev [t0,bLV0.res,h21]
 have t0_22 : t0.getReg .x22=W 0:=rfl
 have t0_23 : t0.getReg .x23=W (0x300+r*4096+d*2 ^ 28):=by
   ev [t0,bLV0.res,henv.m_r,henv.m_d,show (12#64).toNat % 64=12 from rfl,show (28#64).toNat % 64=28 from rfl]
   exact hhdr_val
 have t0_24 : t0.getReg .x24=W (sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r)):=by
   ev [t0,bLV0.res,henv.m_lf,henv.m_dmax,henv.m_d];exact hsib_val
 have t0_25 : t0.getReg .x25=W (slotA (1+ftsEdgeOff r+d)):=by
   ev [t0,bLV0.res,UnOp.eval,LoadKind.fromWord,henv.m_cap,henv.m_d,show (5#64).toNat % 64=5 from rfl]
   exact hslot_val
 have t0_26 : t0.getReg .x26=W (CodeW.capAt gd.pos.U ow r d):=by
   ev [t0,bLV0.res,henv.m_cap,henv.m_d,show (3#64).toNat % 64=3 from rfl];exact hcap_val
 have t0_27 : t0.getReg .x27=W ((ownerDigits gd r ow).getD d 0):=by
   ev [t0,bLV0.res,henv.m_d,show (3#64).toNat % 64=3 from rfl,hdig_addr,hdig_addr2];exact hdig_val
 have t0_pc : t0.pc=if d=0 then pcO 141 else pcO 137:=by
   ev [t0,bLV0.res,henv.m_d]
   by_cases h : d=0
   · subst h;decide
   · rw [if_neg h,if_neg (by rw [beq_iff_eq,ofNat_inj (by omega) (by decide)];exact h)];rfl
 by_cases hd_zero : d=0
 · rw [if_pos hd_zero] at t0_pc
   refine ⟨t0,31,by decide,hs0,t0_pc,hok,hregs_base t0_8 t0_9 ?_ t0_19 t0_20 t0_21 t0_22 t0_23 t0_24 t0_25 t0_26 t0_27,f0⟩
   rw [qln,if_pos (Or.inl hd_zero)];exact t0_18
 · rw [if_neg hd_zero] at t0_pc
   have hs1 : Steps im t0 1 1 (bLV1.res.toState t0):=blk bLV1 hc (by decide) t0_pc trivial
   let t1:=bLV1.res.toState t0
   have f1 : Fr [] [] t0 t1:=frR rfl rfl _
   have t1_pc : t1.pc=if r=0 then pcO 141 else pcO 138:=by
     ev [t1,bLV1.res,show t0.getReg .x7=W r from by ev [t0,bLV0.res,henv.m_r]]
     by_cases h : r=0
     · subst h;decide
     · rw [if_neg h,if_neg (by rw [beq_iff_eq,ofNat_inj (by omega) (by decide)];exact h)];rfl
   by_cases hr_zero : r=0
   · rw [if_pos hr_zero] at t1_pc
     refine ⟨t1,32,by decide,hs0.trans hs1,t1_pc,hok,hregs_base t0_8 t0_9 ?_ t0_19 t0_20 t0_21 t0_22 t0_23 t0_24 t0_25 t0_26 t0_27,
       f0.trans (f1.weaken (by decide) (by simp [Sub]))⟩
     rw [qln,if_pos (Or.inr hr_zero)];exact t0_18
   · rw [if_neg hr_zero] at t1_pc
     have hs2 : Steps im t1 3 3 (bLV2.res.toState t1):=blk bLV2 hc (by decide) t1_pc trivial
     let t2:=bLV2.res.toState t1
     have f2 : Fr [.x18] [] t1 t2:=frR rfl rfl _
     have kp2 : ∀ reg,reg ∉ [Reg.x18]→t2.getReg reg=t0.getReg reg:=fun reg hr' =>
       (f2.1 reg hr').trans (f1.1 reg (by simp))
     refine ⟨t2,35,le_rfl,(hs0.trans hs1).trans hs2,rfl,hok,hregs_base
       ((kp2 .x8 (by decide)).trans t0_8) ((kp2 .x9 (by decide)).trans t0_9) ?_
       ((kp2 .x19 (by decide)).trans t0_19) ((kp2 .x20 (by decide)).trans t0_20)
       ((kp2 .x21 (by decide)).trans t0_21) ((kp2 .x22 (by decide)).trans t0_22)
       ((kp2 .x23 (by decide)).trans t0_23) ((kp2 .x24 (by decide)).trans t0_24)
       ((kp2 .x25 (by decide)).trans t0_25) ((kp2 .x26 (by decide)).trans t0_26)
       ((kp2 .x27 (by decide)).trans t0_27),
       f0.trans ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub])))⟩
     rw [qln,if_neg (by omega)];rfl
theorem qlW (hc : HJ im 0x5a98 ownerCode) {gd : GoodDigest} {r ow dst d : Nat}
    (hr : r < 15) (hd : d < roundL r) (hd0' : r=0→d=3) (hpc : s.pc=pcO 174) (henv : Env s gd r ow dst d)
    (h8 : s.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow))
    (h20 : s.getReg .x20=W (2 ^ (d+1)))
    (h23 : s.getReg .x23=W (0x300+r*4096+d*2 ^ 28)) :
    if d=0∨(r=0∧d=3) then
      ∃ t k,k≤8∧Steps im s k k t∧t.pc=pcO 213∧Fr allClob [] s t
    else
      ∃ t,Steps im s 15 15 t∧t.pc=pcO 189 ∧
        t.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow)∧t.getReg .x9=W 0x5c200 ∧
        t.getReg .x18=W 0x5c400∧t.getReg .x19=W 0∧t.getReg .x20=W (2 ^ d) ∧
        t.getReg .x23=W (0x500+r*4096+d*2 ^ 28)∧Fr allClob [] s t:=by
  have hrl : roundL r≤4:=by unfold roundL;split_ifs <;> omega
  have hd4 : d < 4:=by omega
  have hne14 : 0x300+r*4096+d*2 ^ 28≠0x2000e300:=by
    intro h
    have hr14 : r=14:=by omega
    subst hr14
    simp only [roundL,show ¬ (14 : Nat) < 2 by decide,show ¬ (14 : Nat) < 14 by decide,ite_false] at hd
    omega
  have hs0 : Steps im s 3 3 (bD0.res.toState s):=blk bD0 hc (by decide) hpc trivial
  let t0:=bD0.res.toState s
  have f0 : Fr [.x5] [] s t0:=frR rfl rfl _
  have p0 : t0.pc=pcO 177:=by
    ev [t0,bD0.res,h23]
    rw [if_neg (by rw [beq_iff_eq,show (536929024#64 : Word)=W 0x2000e300 from rfl,
      ofNat_inj (by omega) (by decide)];exact hne14)];rfl
  have hs1 : Steps im t0 4 4 (bD1.res.toState t0):=blk bD1 hc (by decide) p0 trivial
  let t1:=bD1.res.toState t0
  have f1 : Fr [.x5, .x6, .x7] [] t0 t1:=frR rfl rfl _
  have p1 : t1.pc=if d=0 then pcO 213 else pcO 181:=by
    ev [t1,bD1.res,show t0.getMem 0x4530#64=W d from (f0.2 _ (by simp)).trans henv.m_d]
    by_cases h : d=0
    · subst h;decide
    · rw [if_neg h,if_neg (by rw [beq_iff_eq,ofNat_inj (by omega) (by decide)];exact h)];rfl
  have f01 : Fr allClob [] s t1 :=
    (f0.weaken (by decide) (by simp [Sub])).trans (f1.weaken (by decide) (by simp [Sub]))
  split_ifs with hstop
  · by_cases hd0 : d=0
    · rw [if_pos hd0] at p1
      exact ⟨t1,7,by decide,hs0.trans hs1,p1,f01⟩
    · have hr0 : r=0:=by omega
      rw [if_neg hd0] at p1
      have hs2 : Steps im t1 1 1 (bD2.res.toState t1):=blk bD2 hc (by decide) p1 trivial
      let t2:=bD2.res.toState t1
      have f2 : Fr [] [] t1 t2:=frR rfl rfl _
      have p2 : t2.pc=pcO 213:=by
        ev [t2,bD2.res,show t1.getReg .x7=W r from by ev [t1,bD1.res,show t0.getMem 0x4500#64=W r from (f0.2 _ (by simp)).trans henv.m_r]]
        subst hr0;decide
      exact ⟨t2,8,le_rfl,(hs0.trans hs1).trans hs2,p2,f01.trans (f2.weaken (by decide) (by simp [Sub]))⟩
  · have hd0 : d≠0:=by omega
    have hr0 : r≠0:=fun h => by have:=hd0' h;omega
    rw [if_neg hd0] at p1
    have hs2 : Steps im t1 1 1 (bD2.res.toState t1):=blk bD2 hc (by decide) p1 trivial
    let t2:=bD2.res.toState t1
    have f2 : Fr [] [] t1 t2:=frR rfl rfl _
    have p2 : t2.pc=pcO 182:=by
      ev [t2,bD2.res,show t1.getReg .x7=W r from by ev [t1,bD1.res,show t0.getMem 0x4500#64=W r from (f0.2 _ (by simp)).trans henv.m_r]]
      rw [if_neg (by rw [beq_iff_eq,ofNat_inj (by omega) (by decide)];exact hr0)];rfl
    have hs3 : Steps im t2 7 7 (bD3.res.toState t2):=blk bD3 hc (by decide) p2 trivial
    let t3:=bD3.res.toState t2
    have f3 : Fr [.x9, .x18, .x19, .x20, .x23] [] t2 t3:=frR rfl rfl _
    have kp2 : ∀ reg,reg ∉ [Reg.x5, .x6, .x7]→t2.getReg reg=s.getReg reg:=fun reg hr' =>
      (f2.1 reg (by simp)).trans ((f1.1 reg hr').trans (f0.1 reg (by intro h;simp at h;subst h;exact hr' (by simp))))
    have h2d1 : 2 ^ (d+1) < 2 ^ 64:=by interval_cases d <;> decide
    refine ⟨t3,((hs0.trans hs1).trans hs2).trans hs3,rfl,
      (f3.1 .x8 (by decide)).trans ((kp2 .x8 (by decide)).trans h8),rfl,rfl,rfl, ?_, ?_,
      (f01.trans (f2.weaken (by decide) (by simp [Sub]))).trans (f3.weaken (by decide) (by simp [Sub]))⟩
    · ev [t3,bD3.res,(kp2 .x20 (by decide)).trans h20,shr_nat 1 h2d1]
      congr 1;rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
    · ev [t3,bD3.res,(kp2 .x23 (by decide)).trans h23,IU]
      congr 1;omega
def qll (act : Bool) (r dst ow d : Nat) : List (Nat × Nat) :=
 [hbR,(0x4530,0x4538),(0x5c200,0x5c600),(ownerBase dst r ow,ownerBase dst r (ow+1)),
  if act then (slotA (1+edgeStart r),slotA (1+ftsEdgeOff r+d+1)) else (0,0)]
def qlv (U ow r : Nat) : Nat→Nat
  | 0 => 0
  | d+1 =>
      35+2 ^ (d+1)*(83+21*CodeW.capAt U ow r d) +
      if d=0∨(r=0∧d=3) then 8
      else 15+2 ^ d*54+5+4+qlv U ow r d
def qlw (U ow r : Nat) : Nat→Nat
  | 0 => 0
  | d+1 =>
      2 ^ (d+1)*CodeW.capAt U ow r d +
      if d=0∨(r=0∧d=3) then 0
      else 2 ^ d+qlw U ow r d
theorem qlD (hc : HJ im 0x5a98 ownerCode) {gd : GoodDigest} {r ow src dst : Nat}
    (hr : r < 15) (how : ow < nOwners gd.pos.U r) (hbuf : buffers r src dst) :
    ∀ (k : Nat) (cur : List Node) (s : F7) (inp st : Nat),
      0 < k→k≤roundL r→(r=0→k=4) →
      s.pc=pcO 106→Env s gd r ow dst (k - 1) →
      s.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow)→s.getReg .x9=W inp→s.getReg .x21=W st →
      inp % 8=0→st % 8=0→0x5c400≤ inp→inp+st*2 ^ k+24≤0x100000 →
      (k=1∨r=0→inp+st*2 ^ k+24≤ownerBase dst r ow∨ownerBase dst r (ow+1)≤ inp) →
      (∀ j < 2 ^ k,Nd s (inp+st*j) (cur.getD j 0)) →
      Run im s (ftsClimbM gd.pos.U gd.pos.nat r ow (gd.ch.leaf r) (ownerDigits gd r ow) k cur)
        (qlv gd.pos.U ow r k) (qlw gd.pos.U ow r k) fun t res =>
          t.pc=pcO 213 ∧
          Fr allClob (qll (decide (ow=gd.owner r)) r dst ow (k - 1)) s t ∧
          res.1.length=(if r=0 then 16 else 2) ∧
          Arr t (ownerBase dst r ow) (if r=0 then 16 else 2) (fun j => res.1.getD j 0) ∧
          res.2.length=edgeCount r k ∧
          (ow=gd.owner r → ∀ j < edgeCount r k,Nd t (slotA (1+edgeStart r+j)) (res.2.getD j 0)):=by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk;omega
  | succ d ih =>
    intro cur s inp st _ hk hr0 hpc henv h8 h9 h21 hin8 hst8 hinlo hinhi hio hin
    have hd : d < roundL r:=by omega
    have hrl : roundL r≤4:=by unfold roundL;split_ifs <;> omega
    have hd4 : d < 4:=by omega
    have h2d1 : 2 ^ (d+1)≤16:=by interval_cases d <;> decide
    have hoff:=off_le r hr
    obtain ⟨hob8,hobLo,hobStep,hobHi,hdstHi⟩:=qlp hr how hbuf
    have hd0 : r=0→d=3:=fun h => by have:=hr0 h;omega
    obtain ⟨t1,k1,hk1,s1,p1,ok1,rg1,f1⟩:=ql7 hc hr how hbuf hd hd0 hpc henv h8 h9 h21 hin8 hst8 hinlo hinhi
      (fun h => hio (by rcases h with rfl | rfl <;> simp)) (g:=fun j => cur.getD j 0)
    have hfl : qlx r d=0:=by
      unfold qlx;split_ifs with h
      · exfalso;rcases h with ⟨rfl,rfl⟩;simp [roundL] at hd
      · rfl
    have hin1 : InAt t1 (qlj gd r ow dst d inp st fun j => cur.getD j 0):=by
      intro j hj
      have hnd:=hin j hj
      have m:=fun a => f1.2 a (by simp)
      refine ⟨(m _).trans hnd.1,(m _).trans hnd.2.1, ?_⟩
      simp only [qlj,CL.flag,hfl,ql6,show (0 : Nat)≠1 by decide,ite_false]
      exact (m _).trans hnd.2.2
    have hcl:=ql1 hc ok1 (Nat.two_pow_pos (d+1)) p1 rg1 hin1
    have hlf_lt : gd.ch.leaf r < 2 ^ roundL r:=qlA gd hr
    have hwr_sub : Sub (qlj gd r ow dst d inp st fun j => cur.getD j 0).wr
        (qll (decide (ow=gd.owner r)) r dst ow d):=by
      intro x hx
      simp only [CL.wr,qlj,List.mem_cons,JL,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hbR,by simp [qll],le_rfl,le_rfl⟩
      · unfold qln;split_ifs with hc0
        · refine ⟨(ownerBase dst r ow,ownerBase dst r (ow+1)),by simp [qll],le_rfl, ?_⟩
          rcases hc0 with rfl | rfl
          · have hp1 : ownerPairs r=1:=by
              unfold ownerPairs;split_ifs with h0
              · exfalso;have:=hd0 h0;omega
              · rfl
            omega
          · have h3:=hd0 rfl;subst h3;have : ownerPairs 0=8:=rfl;omega
        · exact ⟨(0x5c200,0x5c600),by simp [qll],le_rfl,by omega⟩
      · by_cases hact : ow=gd.owner r
        · have hsib : sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d+1):=by
            rw [decide_eq_true hact];exact qlB hd hlf_lt
          simp only [hsib,ite_true]
          refine ⟨(slotA (1+edgeStart r),slotA (1+ftsEdgeOff r+d+1)),
            by simp [qll,decide_eq_true hact], ?_, ?_⟩
          · unfold slotA edgeStart;split_ifs with h0
            · have:=hd0 h0;subst h0;simp [ftsEdgeOff];omega
            · omega
          · unfold slotA;omega
        · have hsib : ¬ sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d+1):=by
            rw [decide_eq_false hact]
            have hge:=qlQ (lf:=gd.ch.leaf r) hd
            omega
          simp only [hsib,ite_false]
          exact ⟨(0,0),by simp [qll,decide_eq_false hact],le_rfl,le_rfl⟩
    rw [ftsClimbM,qlv,qlw]
    have hdisj_cl : ∀ n,(Survive.RO_FOLD_ODD≤n∨(0x1240≤n∧n < 0x1260)∨(0x4500≤n∧n < 0x4540)) →
        ∀ x ∈ (qlj gd r ow dst d inp st fun j => cur.getD j 0).wr,n < x.1∨x.2≤n:=by
      intro n hn x hx
      simp only [CL.wr,qlj,List.mem_cons,JL,or_false] at hx
      unfold Survive.RO_FOLD_ODD at hn
      rcases hx with rfl | rfl | rfl
      · dsimp [hbR];omega
      · unfold qln;split_ifs <;> omega
      · by_cases hs : sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d+1)
        · simp only [hs,ite_true];unfold slotA;omega
        · simp only [hs,ite_false];omega
    dsimp only [qlj,CL.cap,CL.e] at hcl
    by_cases hstop : d=0∨(r=0∧d=3)
    · rw [if_pos hstop,if_pos hstop]
      have hrun:=Run.steps s1 le_rfl hcl
      refine (Run.bind (K':=8) (B':=0) hrun fun t2 ch ⟨hl2,p2,rg2,f2,arr2,ed2⟩ => ?_).mono
        (by omega) (by omega) fun _ _ h => h
      dsimp only;rw [if_pos hstop]
      have henv2 : Env t2 gd r ow dst d:=(henv.frame f1.2 (by simp) (by simp) (by simp)).frame f2.2
        (fun n hn => hdisj_cl n (Or.inl hn)) (fun n h1 h2 => hdisj_cl n (Or.inr (Or.inl ⟨h1,h2⟩)))
        (fun n h1 h2 => hdisj_cl n (Or.inr (Or.inr ⟨h1,h2⟩)))
      have hdisp:=qlW hc hr hd hd0 p2 henv2 rg2.x8 rg2.x20 rg2.x23
      rw [if_pos hstop] at hdisp
      obtain ⟨t3,k3,hk3,s3,p3,f3⟩:=hdisp
      have fall : Fr allClob (qll (decide (ow=gd.owner r)) r dst ow d) s t3 :=
        ((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (fun _ h => h) hwr_sub)).trans
          (f3.weaken (fun _ h => h) (by simp [Sub]))
      refine (Run.steps s3 le_rfl (Run.ret ⟨p3,fall, ?_, ?_, ?_, ?_⟩)).mono (by omega) le_rfl fun _ _ h => h
      · simp only [List.length_map,hl2]
        rcases hstop with rfl | ⟨rfl,rfl⟩
        · have hrn : r≠0:=fun h0 => by have:=hd0 h0;omega
          simp [hrn]
        · decide
      · have hout : qln r d dst ow=ownerBase dst r ow:=by
          unfold qln;rcases hstop with rfl | ⟨rfl,rfl⟩ <;> simp
        have hcnt : (if r=0 then 16 else 2)=2 ^ (d+1):=by
          rcases hstop with rfl | ⟨rfl,rfl⟩
          · have hrn : r≠0:=fun h0 => by have:=hd0 h0;omega
            simp [hrn]
          · decide
        rw [hcnt]
        intro j hj
        have hnd:=(arr2 j hj).frame f3.2 (by dsimp [qlj];rw [hout];omega) (by simp)
        dsimp only [qlj] at hnd
        rw [hout] at hnd
        simpa [List.getD_eq_getElem?_getD,hl2,hj] using hnd
      · simp only [List.length_singleton,edgeCount]
        rcases hstop with rfl | ⟨rfl,rfl⟩
        · have hrn : r≠0:=fun h0 => by have:=hd0 h0;omega
          simp [hrn]
        · decide
      · intro hact j hj
        have hec : edgeCount r (d+1)=1:=by
          unfold edgeCount;rcases hstop with rfl | ⟨rfl,rfl⟩
          · have hrn : r≠0:=fun h0 => by have:=hd0 h0;omega
            simp [hrn]
          · decide
        obtain rfl : j=0:=by omega
        have hslot : slotA (1+edgeStart r+0)=slotA (1+ftsEdgeOff r+d):=by
          unfold edgeStart;rcases hstop with rfl | ⟨rfl,rfl⟩
          · have hrn : r≠0:=fun h0 => by have:=hd0 h0;omega
            simp [hrn]
          · rfl
        rw [hslot]
        have hsib : sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d+1):=by
          rw [decide_eq_true hact];exact qlB hd hlf_lt
        have hnd:=(ed2 hsib).frame f3.2 (by dsimp [qlj];unfold slotA;omega) (by simp)
        simp only [sibOf,decide_eq_true hact,ite_true] at hnd
        exact hnd
    · rw [if_neg hstop,if_neg hstop]
      have hd1 : 1≤d:=by omega
      have hr1 : 1≤r:=by
        by_contra h0
        have hr0' : r=0:=by omega
        exact hstop (Or.inr ⟨hr0',hd0 hr0'⟩)
      have hrun:=Run.steps s1 le_rfl hcl
      refine (Run.bind (K':=15+2 ^ d*54+5+4+qlv gd.pos.U ow r d)
        (B':=2 ^ d+qlw gd.pos.U ow r d) hrun fun t2 ch ⟨hl2,p2,rg2,f2,arr2,ed2⟩ => ?_).mono
        (by omega) (by omega) fun _ _ h => h
      dsimp only;rw [if_neg hstop]
      have henv2 : Env t2 gd r ow dst d:=(henv.frame f1.2 (by simp) (by simp) (by simp)).frame f2.2
        (fun n hn => hdisj_cl n (Or.inl hn)) (fun n h1 h2 => hdisj_cl n (Or.inr (Or.inl ⟨h1,h2⟩)))
        (fun n h1 h2 => hdisj_cl n (Or.inr (Or.inr ⟨h1,h2⟩)))
      have hdisp:=qlW hc hr hd hd0 p2 henv2 rg2.x8 rg2.x20 rg2.x23
      rw [if_neg hstop] at hdisp
      obtain ⟨t3,s3,p3,r8_3,r9_3,r18_3,r19_3,r20_3,r23_3,f3⟩:=hdisp
      have harr3 : Arr t3 0x5c200 (2 ^ (d+1)) fun j => (ch.map Prod.fst).getD j 0:=by
        have hout : qln r d dst ow=0x5c200:=by unfold qln;rw [if_neg (by omega)]
        intro j hj
        have hnd:=(arr2 j hj).frame f3.2 (by dsimp [qlj];rw [hout];omega) (by simp)
        dsimp only [qlj] at hnd
        rw [hout] at hnd
        simpa [List.getD_eq_getElem?_getD,hl2,hj] using hnd
      have hnl:=qmm hc hr1 hr hd1 hd4 harr3 p3 r8_3 r9_3 r18_3 r19_3 r20_3 r23_3
        ((f3.2 _ (by simp)).trans henv2.m_d)
      refine (Run.steps s3 le_rfl (Run.bind hnl (K':=4+qlv gd.pos.U ow r d) (B':=qlw gd.pos.U ow r d)
        fun t4 nxt ⟨hl4,p4,r8_4,m4_d,arr4,f4⟩ => ?_)).mono (by omega) (by omega) fun _ _ h => h
      have hs5 : Steps im t4 4 4 (bCLIMB.res.toState t4):=blk bCLIMB hc (by decide) p4 trivial
      let t5:=bCLIMB.res.toState t4
      have f5 : Fr [.x9, .x21] [] t4 t5:=frR rfl rfl _
      have henv5 : Env t5 gd r ow dst (d - 1):=by
        have hnl_far : ∀ n,(Survive.RO_FOLD_ODD≤n∨(0x1240≤n∧n < 0x1260) ∨
            (0x4500≤n∧n < 0x4520∨0x4538≤n∧n < 0x4540)) →
            ∀ x ∈ [hbR,(0x4530,0x4538),(0x5c400,0x5c600)],n < x.1∨x.2≤n:=by
          intro n hn x hx;unfold Survive.RO_FOLD_ODD at hn
          simp [hbR] at hx;rcases hx with rfl | rfl | rfl <;> omega
        have henv4 : Env t4 gd r ow dst (d - 1) :=
          (henv2.frame f3.2 (by simp) (by simp) (by simp)).stepD f4.2 m4_d
            (fun n hn => hnl_far n (Or.inl hn))
            (fun n h1 h2 => hnl_far n (Or.inr (Or.inl ⟨h1,h2⟩)))
            (fun n hn => hnl_far n (Or.inr (Or.inr hn)))
        exact henv4.frame f5.2 (by simp) (by simp) (by simp)
      have harr5 : ∀ j < 2 ^ d,Nd t5 (0x5c400+32*j) (nxt.getD j 0) :=
        fun j hj => (arr4 j hj).frame f5.2 (by omega) (by simp)
      have h2d : 2 ^ d≤8:=by interval_cases d <;> decide
      have hrec:=ih nxt t5 0x5c400 32 (by omega) (by omega) (fun h0 => by omega)
        rfl henv5 ((f5.1 .x8 (by decide)).trans r8_4) rfl rfl
        (by decide) (by decide) le_rfl (by omega) (fun _ => Or.inl (by omega)) harr5
      refine (Run.steps hs5 le_rfl (Run.bind hrec (K':=0) (B':=0) fun t6 res ⟨p6,f6,hl6,arr6,el6,ed6⟩ => ?_)).mono
        (by omega) (by omega) fun _ _ h => h
      have hsub_nl : Sub [hbR,(0x4530,0x4538),(0x5c400,0x5c600)]
          (qll (decide (ow=gd.owner r)) r dst ow d):=by
        intro x hx;simp at hx;rcases hx with rfl | rfl | rfl
        · exact ⟨hbR,by simp [qll],le_rfl,le_rfl⟩
        · exact ⟨(0x4530,0x4538),by simp [qll],le_rfl,le_rfl⟩
        · exact ⟨(0x5c200,0x5c600),by simp [qll],by omega,le_rfl⟩
      have hsub_rec : Sub (qll (decide (ow=gd.owner r)) r dst ow (d - 1))
          (qll (decide (ow=gd.owner r)) r dst ow d):=by
        intro x hx;simp only [qll,List.mem_cons,JL,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hbR,by simp [qll],le_rfl,le_rfl⟩
        · exact ⟨(0x4530,0x4538),by simp [qll],le_rfl,le_rfl⟩
        · exact ⟨(0x5c200,0x5c600),by simp [qll],le_rfl,le_rfl⟩
        · exact ⟨(ownerBase dst r ow,ownerBase dst r (ow+1)),by simp [qll],le_rfl,le_rfl⟩
        · split_ifs with ha
          · exact ⟨(slotA (1+edgeStart r),slotA (1+ftsEdgeOff r+d+1)),
              by simp [qll,ha],le_rfl,by unfold slotA;omega⟩
          · exact ⟨(0,0),by simp [qll,ha],le_rfl,le_rfl⟩
      have fall : Fr allClob (qll (decide (ow=gd.owner r)) r dst ow d) s t6 :=
        ((((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (fun _ h => h) hwr_sub)).trans
          (f3.weaken (fun _ h => h) (by simp [Sub]))).trans
          ((f4.weaken (fun _ h => h) hsub_nl).trans (f5.weaken (by decide) (by simp [Sub])))).trans
          (f6.weaken (fun _ h => h) hsub_rec)
      refine Run.ret ⟨p6,fall,hl6,arr6, ?_, ?_⟩
      · simp only [List.length_append,List.length_singleton,el6,edgeCount,if_neg (show r≠0 by omega),Nat.sub_zero]
      · intro hact j hj
        have hrn : r≠0:=by omega
        simp only [edgeCount,hrn,ite_false,Nat.sub_zero] at hj ⊢
        rw [getD_push,el6];simp only [edgeCount,hrn,ite_false,Nat.sub_zero]
        by_cases hlt : j < d
        · rw [if_pos hlt]
          exact ed6 hact j (by simp [edgeCount,hrn,hlt])
        · have hjd : j=d:=by omega
          rw [if_neg hlt,if_pos hjd,hjd]
          have hsib : sibOf (decide (ow=gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d+1):=by
            rw [decide_eq_true hact];exact qlB hd hlf_lt
          have hnd2:=ed2 hsib
          have hslot : slotA (1+edgeStart r+d)=slotA (1+ftsEdgeOff r+d):=by
            unfold edgeStart;rw [if_neg hrn]
          rw [hslot]
          have hnd5:=((hnd2.frame f3.2 (by unfold slotA;omega) (by simp)).frame
            f4.2 (by unfold slotA;omega) (by intro x hx;simp [hbR] at hx;rcases hx with rfl | rfl | rfl <;> (unfold slotA;omega))).frame
            f5.2 (by unfold slotA;omega) (by simp)
          have hnd6:=hnd5.frame f6.2 (by unfold slotA;omega) (by
            intro x hx;simp only [qll,List.mem_cons,JL,or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · dsimp [hbR];unfold slotA;omega
            · unfold slotA;omega
            · unfold slotA;omega
            · unfold slotA;omega
            · split_ifs <;> (unfold slotA;omega))
          simp only [sibOf,decide_eq_true hact,ite_true] at hnd6
          exact hnd6
structure Saved (s0 t : F7) : Prop where
 m1 : t.getMem 0xf9fff8#64=s0.getReg .x1
 m8 : t.getMem 0xf9fff0#64=s0.getReg .x8
 m9 : t.getMem 0xf9ffe8#64=s0.getReg .x9
 m18 : t.getMem 0xf9ffe0#64=s0.getReg .x18
 m19 : t.getMem 0xf9ffd8#64=s0.getReg .x19
 m20 : t.getMem 0xf9ffd0#64=s0.getReg .x20
 m21 : t.getMem 0xf9ffc8#64=s0.getReg .x21
 m22 : t.getMem 0xf9ffc0#64=s0.getReg .x22
 m23 : t.getMem 0xf9ffb8#64=s0.getReg .x23
 m24 : t.getMem 0xf9ffb0#64=s0.getReg .x24
 m25 : t.getMem 0xf9ffa8#64=s0.getReg .x25
 m26 : t.getMem 0xf9ffa0#64=s0.getReg .x26
 m27 : t.getMem 0xf9ff98#64=s0.getReg .x27
theorem Saved.frame {s0 s t : F7} {rs : List (Nat × Nat)} (h : Saved s0 s)
   (hm : GR rs s t) (hdisj : ∀ n,0xf9ff98≤n→n < 0xfa0000 → ∀ x ∈ rs,n < x.1∨x.2≤n) :
   Saved s0 t :=
 ⟨(qlh hm (by decide) (hdisj 0xf9fff8 (by decide) (by decide))).trans h.m1,
  (qlh hm (by decide) (hdisj 0xf9fff0 (by decide) (by decide))).trans h.m8,
  (qlh hm (by decide) (hdisj 0xf9ffe8 (by decide) (by decide))).trans h.m9,
  (qlh hm (by decide) (hdisj 0xf9ffe0 (by decide) (by decide))).trans h.m18,
  (qlh hm (by decide) (hdisj 0xf9ffd8 (by decide) (by decide))).trans h.m19,
  (qlh hm (by decide) (hdisj 0xf9ffd0 (by decide) (by decide))).trans h.m20,
  (qlh hm (by decide) (hdisj 0xf9ffc8 (by decide) (by decide))).trans h.m21,
  (qlh hm (by decide) (hdisj 0xf9ffc0 (by decide) (by decide))).trans h.m22,
  (qlh hm (by decide) (hdisj 0xf9ffb8 (by decide) (by decide))).trans h.m23,
  (qlh hm (by decide) (hdisj 0xf9ffb0 (by decide) (by decide))).trans h.m24,
  (qlh hm (by decide) (hdisj 0xf9ffa8 (by decide) (by decide))).trans h.m25,
  (qlh hm (by decide) (hdisj 0xf9ffa0 (by decide) (by decide))).trans h.m26,
  (qlh hm (by decide) (hdisj 0xf9ff98 (by decide) (by decide))).trans h.m27⟩
theorem qlU (p : HTPos) : p.nat < 2 ^ 40:=by
 have h0 : p.lf0.val < 512:=p.lf0.isLt;have h1 : p.lf1.val < 992:=p.lf1.isLt
 have h2 : p.lf2.val < 512:=p.lf2.isLt;have h3 : p.lf3.val < 412:=p.lf3.isLt
 unfold HTPos.nat;omega
theorem qlM {pos ow : Nat} (hp : pos < 2 ^ 40) (ho : ow < 2 ^ 16) :
  W pos+(W ow <<< (48 : Nat))=W (bgsWord1 pos 0 ow):=by
 rw [shl_nat,IU]
 unfold bgsWord1
 rw [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt ho]
 congr 1
theorem entry_run (hc : HJ im 0x5a98 ownerCode) {gd : GoodDigest} {r ow src dst : Nat}
   (hr : r < 15) (how : ow < nOwners gd.pos.U r)
   (hpc : s.pc=0x5a98#64) (hsp : s.getReg .x2=0xfa0000#64) (hpos : s.getMem 0x10e0#64=W gd.pos.nat)
   (h10 : s.getReg .x10=W r) (h11 : s.getReg .x11=W ow) (h12 : s.getReg .x12=W src)
   (h13 : s.getReg .x13=(if decide (ow=gd.owner r) then W (gd.ch.leaf r) else -1))
   (h14 : s.getReg .x14=W (ownerBase dst r ow)) (h15 : s.getReg .x15=W (Survive.roundCap gd.pos.U ow r)) :
   ∃ t,Steps im s 24 24 t∧t.pc=(if r=14 then pcO 49 else pcO 24) ∧
     t.getReg .x2=0xfa0000#64∧t.getReg .x5=0x4000#64∧t.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow) ∧
     t.getReg .x10=W r∧t.getReg .x11=W ow∧t.getReg .x12=W src ∧
     t.getReg .x13=(if decide (ow=gd.owner r) then W (gd.ch.leaf r) else -1) ∧
     t.getReg .x14=W (ownerBase dst r ow)∧t.getReg .x15=W (Survive.roundCap gd.pos.U ow r) ∧
     t.getMem 0x4500#64=W r∧t.getMem 0x4508#64=W (Survive.roundCap gd.pos.U ow r) ∧
     t.getMem 0x4510#64=(if decide (ow=gd.owner r) then W (gd.ch.leaf r) else -1) ∧
     t.getMem 0x4518#64=W (ownerBase dst r ow) ∧
     Saved s t∧Fr allClob [(0x4500,0x4520),(0xf9ff98,0xfa0000)] s t:=by
 have how16 : ow < 2 ^ 16:=lt_of_lt_of_le how ((nOwners_cap gd.pos r).1.trans (by unfold nCap;split_ifs <;> decide))
 have hs0 : Steps im s 24 24 (bE0.res.toState s):=blk bE0 hc (by decide) hpc (by
   ev [bE0.res,hsp];decide)
 let t:=bE0.res.toState s
 have hm : GR [(0x4500,0x4520),(0xf9ff98,0xfa0000)] s t:=by
   intro x hx
   have h1:=hx _ (List.mem_cons_self ..)
   have h2:=hx _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
   dsimp only at h1 h2
   have ne1 (a : Word) (ha : 0x4500≤a.toNat∧a.toNat < 0x4520) : x≠a:=by rintro rfl;omega
   have ne2 (a : Word) (ha : 0xf9ff98≤a.toNat∧a.toNat < 0xfa0000) : x≠a:=by rintro rfl;omega
   rw [show t.getMem x=memEval s bE0.res.st.mem x from rfl,memEval_eq_of_ne]
   intro kv hkv
   simp only [bE0.res,List.mem_cons,JL,or_false] at hkv
   rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
     simp only [Addr.eval,E.eval,hsp]
   all_goals first | exact ne1 _ (by decide) | exact ne2 _ (by decide)
 have hmem_at : ∀ (a : Word),t.getMem a=memEval s bE0.res.st.mem a:=fun _ => rfl
 refine ⟨t,hs0, ?_,by ev [t,bE0.res,hsp],rfl, ?_,by ev [t,bE0.res,h10],by ev [t,bE0.res,h11],
   by ev [t,bE0.res,h12],by ev [t,bE0.res,h13],by ev [t,bE0.res,h14],by ev [t,bE0.res,h15],
   ?_, ?_, ?_, ?_, ?_,⟨HX rfl s _,hm⟩⟩
 · ev [t,bE0.res,h10]
   by_cases h : r=14
   · subst h;decide
   · rw [if_neg h,if_neg (by rw [beq_iff_eq,ofNat_inj (by omega) (by decide)];exact h)];rfl
 · ev [t,bE0.res,hpos,h11,show (48#64).toNat % 64=48 from rfl]
   exact qlM (qlU gd.pos) how16
 · rw [hmem_at];simp [bE0.res,memEval,Addr.eval,E.eval,h10]
 · rw [hmem_at];simp [bE0.res,memEval,Addr.eval,E.eval,h15]
 · rw [hmem_at];simp [bE0.res,memEval,Addr.eval,E.eval,h13]
 · rw [hmem_at];simp [bE0.res,memEval,Addr.eval,E.eval,h14]
 · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
     (rw [hmem_at];simp [bE0.res,memEval,Addr.eval,E.eval,hsp])
theorem qmb (hc : HJ im 0x5a98 ownerCode) {s0 u : F7}
   (hpc : u.pc=pcO 213) (hsp : u.getReg .x2=0xfa0000#64) (h1 : s0.getReg .x1=pc 78)
   (hkeep : GB allClob s0 u) (hsav : Saved s0 u) :
   ∃ t,Steps im u 14 14 t∧t.pc=pc 78∧GB callerClob s0 t ∧ ∀ a,t.getMem a=u.getMem a:=by
 have hs : Steps im u 14 14 (bEX.res.toState u):=blk bEX hc (by decide) hpc (by
   ev [bEX.res,hsp];decide)
 let t:=bEX.res.toState u
 have hex_keep : GB [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u t :=
   HX rfl u _
 refine ⟨t,hs, ?_, ?_,fun _ => rfl⟩
 · ev [t,bEX.res,hsp]
   rw [show (0xfa0000#64+18446744073709551608#64 : Word)=0xf9fff8#64 by decide,hsav.m1,h1]
   decide
 · intro reg hreg
   cases reg with
   | x0 => rfl
   | x2 => exact (hex_keep .x2 (by decide)).trans (hkeep .x2 (by decide))
   | x3 => exact (hex_keep .x3 (by decide)).trans (hkeep .x3 (by decide))
   | x4 => exact (hex_keep .x4 (by decide)).trans (hkeep .x4 (by decide))
   | x8 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551600#64 : Word)=0xf9fff0#64 by decide];exact hsav.m8
   | x9 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551592#64 : Word)=0xf9ffe8#64 by decide];exact hsav.m9
   | x18 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551584#64 : Word)=0xf9ffe0#64 by decide];exact hsav.m18
   | x19 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551576#64 : Word)=0xf9ffd8#64 by decide];exact hsav.m19
   | x20 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551568#64 : Word)=0xf9ffd0#64 by decide];exact hsav.m20
   | x21 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551560#64 : Word)=0xf9ffc8#64 by decide];exact hsav.m21
   | x22 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551552#64 : Word)=0xf9ffc0#64 by decide];exact hsav.m22
   | x23 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551544#64 : Word)=0xf9ffb8#64 by decide];exact hsav.m23
   | x24 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551536#64 : Word)=0xf9ffb0#64 by decide];exact hsav.m24
   | x25 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551528#64 : Word)=0xf9ffa8#64 by decide];exact hsav.m25
   | x26 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551520#64 : Word)=0xf9ffa0#64 by decide];exact hsav.m26
   | x27 => ev [t,bEX.res,hsp];rw [show (0xfa0000#64+18446744073709551512#64 : Word)=0xf9ff98#64 by decide];exact hsav.m27
   | _ => exact absurd (by decide) hreg
def qli (act : Bool) (r dst ow : Nat) : List (Nat × Nat) :=
 [hbR,(0x4500,0x4540),(0x5c200,0x5c600),(ownerBase dst r ow,ownerBase dst r (ow+1)),
  (0xf9ff98,0xfa0000),
  if act then (slotA (1+edgeStart r),slotA (1+ftsEdgeOff r+roundL r)) else (0,0),
  if act∧r=14 then (slotA 0,slotA 0+24) else (0,0)]
theorem qlN {act : Bool} {r dst ow : Nat} {s t : F7}
   (h : GR (qli act r dst ow) s t) :
   GR (owR act r (ownerBase dst r ow) (ownerBase dst r (ow+1)) 0xfa0000) s t:=by
 intro a ha
 apply h a
 intro x hx
 simp only [qli,List.mem_cons,JL,or_false] at hx
 rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact ha hbR (by simp [owR])
 · exact ha (0x4500,0x4540) (by simp [owR])
 · exact ha (0x5c200,0x5c600) (by simp [owR])
 · exact ha (ownerBase dst r ow,ownerBase dst r (ow+1)) (by simp [owR])
 · have:=ha (0xfa0000 - 144,0xfa0000) (by simp [owR]);omega
 · cases act
   · simp only [Bool.false_eq_true,ite_false];omega
   · simp only [ite_true]
     have:=ha (slotA (1+edgeStart r),slotA (1+edgeStart r+wL true r)) (by simp [owR])
     have heq:=edgeCount_eq r;unfold wL slotA at *;simp only [ite_true] at *;omega
 · by_cases h14 : act=true∧r=14
   · rcases h14 with ⟨rfl,rfl⟩
     simp only [and_self,ite_true]
     have:=ha (slotA 0,slotA (wG true 14)) (by simp [owR])
     unfold wG gSlot slotA at *;simp only [ite_true] at *;omega
   · simp only [h14,ite_false];omega
theorem qlH {gd : GoodDigest} {act : Bool} {r src dst ow : Nat} (hr : r < 15)
   (how : ow < nOwners gd.pos.U r) (hbuf : buffers r src dst) :
   ∀ n,0x1240≤n→n < 0x1260 → ∀ x ∈ qli act r dst ow,n < x.1∨x.2≤n:=by
 have:=off_le r hr
 obtain ⟨_,hobLo,_,_,_⟩:=qlp hr how hbuf
 intro n h1 h2 x hx
 simp only [qli,List.mem_cons,JL,or_false] at hx
 rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · dsimp [hbR];omega
 · omega
 · omega
 · omega
 · omega
 · split_ifs <;> (try unfold slotA) <;> omega
 · split_ifs <;> (try unfold slotA) <;> omega
theorem qlq {gd : GoodDigest} {act : Bool} {r src dst ow : Nat} (hr : r < 15)
   (how : ow < nOwners gd.pos.U r) (hbuf : buffers r src dst) :
   ∀ n,0xf9ff98≤n→n < 0xfa0000 → ∀ x ∈ qll act r dst ow (roundL r - 1),n < x.1∨x.2≤n:=by
 have:=off_le r hr
 obtain ⟨_,hobLo,_,hobHi,hdstHi⟩:=qlp hr how hbuf
 intro n h1 h2 x hx
 simp only [qll,List.mem_cons,JL,or_false] at hx
 rcases hx with rfl | rfl | rfl | rfl | rfl
 · dsimp [hbR];omega
 · omega
 · omega
 · omega
 · split_ifs <;> (try unfold slotA) <;> omega
theorem qlo (act : Bool) (r dst ow : Nat) :
   Sub (qll act r dst ow (roundL r - 1)) (qli act r dst ow):=by
 have hrl : 1≤roundL r:=by unfold roundL;split_ifs <;> decide
 intro x hx
 simp only [qll,List.mem_cons,JL,or_false] at hx
 rcases hx with rfl | rfl | rfl | rfl | rfl
 · exact ⟨hbR,by simp [qli],le_rfl,le_rfl⟩
 · exact ⟨(0x4500,0x4540),by simp [qli],by omega,by omega⟩
 · exact ⟨(0x5c200,0x5c600),by simp [qli],le_rfl,le_rfl⟩
 · exact ⟨(ownerBase dst r ow,ownerBase dst r (ow+1)),by simp [qli],le_rfl,le_rfl⟩
 · cases act
   · simp only [Bool.false_eq_true,ite_false]
     exact ⟨(0,0),by simp [qli],le_rfl,le_rfl⟩
   · simp only [ite_true]
     exact ⟨(slotA (1+edgeStart r),slotA (1+ftsEdgeOff r+roundL r)),
      by simp [qli],le_rfl,by unfold slotA;omega⟩
theorem qlX {t : F7} {r dst ow : Nat} {top : List Node}
  (harr : Arr t (ownerBase dst r ow) (if r=0 then 16 else 2) fun j => top.getD j 0) :
  TopsAt t (ownerBase dst r ow) ((List.range (if r=0 then 8 else 1)).map fun i => (top.getD (2*i) 0,top.getD (2*i+1) 0)):=by
 intro j hj
 simp only [List.length_map,List.length_range] at hj
 have h1 : 2*j < if r=0 then 16 else 2:=by split_ifs at * <;> omega
 have h2 : 2*j+1 < if r=0 then 16 else 2:=by split_ifs at * <;> omega
 have hg : (((List.range (if r=0 then 8 else 1)).map fun i => (top.getD (2*i) 0,top.getD (2*i+1) 0)).getD j 0) =
   (top.getD (2*j) 0,top.getD (2*j+1) 0):=by
  simp [List.getD_eq_getElem?_getD,hj]
 rw [hg,qlE,qlE]
 have a1:=harr (2*j) h1
 have a2:=harr (2*j+1) h2
 rw [show ownerBase dst r ow+32*(2*j)=ownerBase dst r ow+64*j by omega] at a1
 rw [show ownerBase dst r ow+32*(2*j+1)=ownerBase dst r ow+64*j+32 by omega] at a2
 exact ⟨a1,a2⟩
theorem qlY (U ow r : Nat) :
   (r=14→24+20+4*(83+21*CodeW.capAt U ow 14 2)+3+4+qlv U ow 14 2+14≤11000 ∧
    4*CodeW.capAt U ow 14 2+qlw U ow 14 2≤ownB 14) ∧
   (r=0→24+1+9+(16*58+1)+4+qlv U ow 0 4+14≤11000 ∧
    16+qlw U ow 0 4≤ownB 0) ∧
   (r=1→24+1+2+9+9+qlv U ow 1 4+14≤11000 ∧
    qlw U ow 1 4≤ownB 1) ∧
   (2≤r→ r < 14→24+1+2+13+qlv U ow r 3+14≤11000 ∧
    qlw U ow r 3≤ownB r):=by
 refine ⟨?_, ?_, ?_, ?_⟩
 · rintro rfl
   simp [qlv,qlw,ownB,CodeW.capAt,CodeW.capsAt,CodeW.caps]
 · rintro rfl
   simp [qlv,qlw,ownB,CodeW.capAt,CodeW.capsAt,CodeW.caps]
 · rintro rfl
   simp only [qlv,qlw,ownB,CodeW.capAt,CodeW.capsAt,CodeW.caps,
    show (1 : Nat)≠0 by decide,show (1 : Nat) < 14 by decide,
    show (3 : Nat)≠0 by decide,show (2 : Nat)≠0 by decide,
    or_false,and_true,false_and,ite_true,ite_false]
   split_ifs <;> decide
 · intro h2 h14
   simp only [qlv,qlw,ownB,CodeW.capAt,CodeW.capsAt,CodeW.caps,
    show r≠0 by omega,show r≠1 by omega,h14,
    show (2 : Nat)≠0 by decide,show (1 : Nat)≠0 by decide,
    or_false,false_and,ite_true,ite_false]
   decide
theorem qlt {r ow x : Nat} (hr : 2≤r) (hr14 : r < 14) (hx : x < 8) :
  smGroup r ow x=(8*ow) % 512+x∧smGroup r ow x < 512:=by
 simp only [smGroup,child,roundL,show ¬ r < 2 by omega,hr14,show r≠1 by omega,ite_true,ite_false]
 omega
theorem qlu {ow x : Nat} (hx : x < 16) :
  smGroup 1 ow x=(16*ow) % 512+512*(ow / 256)+x:=by
 simp only [smGroup,child,roundL,show (1 : Nat) < 2 by decide,ite_true]
 omega
theorem qlJ {nd : Node} (h : nd.toNat < 2 ^ 128) : nodeHiBit nd=0:=by
 unfold nodeHiBit
 have hfalse : nd[128]=false:=by
  rw [BitVec.getElem_eq_testBit_toNat,Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
 simp [hfalse]
def qlm (gd : GoodDigest) (seeds : List Node) (ow : Nat) : CL where
 U:=gd.pos.U
 pos:=gd.pos.nat
 r:=14
 ow:=ow
 d:=2
 ds:=ownerDigits gd 14 ow
 inp:=0x50000+64*ow
 st:=16
 n:=4
 out:=0x5c400
 sib:=if decide (ow=gd.owner 14) then gd.ch.leaf 14 else 2 ^ 64 - 1
 slot:=slotA 0
 g:=fun x => seeds.getD (4*ow+x) 0
theorem ql8 (hc : HJ im 0x5a98 ownerCode) {gd : GoodDigest} {seeds : List Node} {ow dst : Nat}
    (how : ow < nOwners gd.pos.U 14)
    (hro : Survive.RodataAt s) (hdigs : OwnerDigs s gd 14 ow) (hsd : SeedsAt s seeds)
    (hpc : s.pc=pcO 49) (h5 : s.getReg .x5=0x4000#64) (h8 : s.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow))
    (h11 : s.getReg .x11=W ow) (h13 : s.getReg .x13=(if decide (ow=gd.owner 14) then W (gd.ch.leaf 14) else -1))
    (h15 : s.getReg .x15=W (Survive.roundCap gd.pos.U ow 14))
    (m0 : s.getMem 0x4500#64=W 14) (m1 : s.getMem 0x4508#64=W (Survive.roundCap gd.pos.U ow 14))
    (m2 : s.getMem 0x4510#64=(if decide (ow=gd.owner 14) then W (gd.ch.leaf 14) else -1))
    (m3 : s.getMem 0x4518#64=W (ownerBase dst 14 ow)) :
    ∃ t1,Steps im s 20 20 t1∧t1.pc=pcO 141 ∧
      (qlm gd seeds ow).Ok∧(qlm gd seeds ow).Regs t1 0 ∧
      InAt t1 (qlm gd seeds ow)∧Env t1 gd 14 ow dst 1 ∧
      Fr allClob [(0x4530,0x4540)] s t1:=by
  have how512 : ow < 512:=lt_of_lt_of_le how (nOwners_cap gd.pos 14).1
  obtain ⟨hcap8,hcapB⟩:=qlC gd.pos.U ow 14 (by decide)
  have hcap2 : (extractByte (s.getMem (W (Survive.roundCap gd.pos.U ow 14))) 2).zeroExtend 64=W (CodeW.capAt gd.pos.U ow 14 2):=by
    simpa [Survive.roundField] using qlr hro (U:=gd.pos.U) (ow:=ow) (r:=14) (j:=2) (by decide) (by decide)
  have hlen14 : 2 < (CodeW.capsAt gd.pos.U ow 14).length:=by simp [CodeW.capsAt,CodeW.caps]
  have hdig2 : s.getMem 0x1250#64=W ((ownerDigits gd 14 ow).getD 2 0):=by
    have hlt : 2 < (ownerDigits gd 14 ow).length:=by rw [(owner_caps gd 14 ow (by decide)).1];exact hlen14
    have:=hdigs 2 hlt
    rwa [show ADDR_BGS_DIGS+W (8*2)=0x1250#64 by decide] at this
  have hs0 : Steps im s 20 20 (bR14.res.toState s):=blk bR14 hc (by decide) hpc (by
    ev [bR14.res,h5,h15,IU]
    exact ⟨by decide,by decide,by omega,av1 (by omega)⟩)
  let t1:=bR14.res.toState s
  have hm1 : GR [(0x4530,0x4540)] s t1:=by
    intro x hx
    have h1:=hx _ (List.mem_singleton.mpr rfl);dsimp only at h1
    have hne (a : Word) (ha : 0x4530≤a.toNat∧a.toNat < 0x4540) : x≠a:=by rintro rfl;omega
    rw [show t1.getMem x=memEval s bR14.res.st.mem x from rfl,memEval_eq_of_ne]
    intro kv hkv;simp only [bR14.res,List.mem_cons,JL,or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval,E.eval,h5] <;> exact hne _ (by decide)
  have f1 : Fr allClob [(0x4530,0x4540)] s t1:=⟨HX rfl s _,hm1⟩
  have hlf_lt : gd.ch.leaf 14 < 4:=qlA gd (by decide)
  have hok14 : (qlm gd seeds ow).Ok:=by
    refine ⟨by dsimp only [qlm];decide,by dsimp only [qlm];decide,by dsimp only [qlm];decide,
      qlO gd (by decide) hlen14,qlL _ _ _ _,
      by dsimp only [qlm];omega,by dsimp only [qlm],by dsimp only [qlm];omega,
      by dsimp only [qlm],by dsimp only [qlm];decide,by dsimp only [qlm,slotA],by dsimp only [qlm,slotA];decide,
      by dsimp only [qlm];omega,by dsimp only [qlm];decide,by dsimp only [qlm,slotA];decide,
      Or.inl (by dsimp only [qlm];omega),Or.inr (by dsimp only [qlm,slotA];omega),Or.inr (by dsimp only [qlm,slotA];decide),
      by dsimp only [qlm];split_ifs <;> omega,bgsWord1_lt _ _ _⟩
  have hrg14 : (qlm gd seeds ow).Regs t1 0:=by
    refine ⟨by ev [t1,bR14.res,h8];rfl, ?_,by ev [t1,bR14.res];dsimp only [qlm],
      by ev [t1,bR14.res],by ev [t1,bR14.res];dsimp only [qlm],
      by ev [t1,bR14.res];dsimp only [qlm],by ev [t1,bR14.res];simp [qlm,CL.flag,qlx],
      by ev [t1,bR14.res];dsimp only [qlm,CL.hdr];decide,
      ?_,by ev [t1,bR14.res];dsimp only [qlm,slotA], ?_, ?_⟩
    · ev [t1,bR14.res,h11,show (6#64).toNat % 64=6 from rfl,shl_nat,IU]
      dsimp only [qlm];congr 1;omega
    · ev [t1,bR14.res,h13];dsimp only [qlm];cases decide (ow=gd.owner 14) <;> rfl
    · ev [t1,bR14.res,UnOp.eval,LoadKind.fromWord,h15];exact hcap2
    · ev [t1,bR14.res];exact hdig2
  have hin14 : InAt t1 (qlm gd seeds ow):=by
    intro j hj
    dsimp only [qlm] at hj
    obtain ⟨⟨w0,w1⟩,hlt⟩:=hsd (4*ow+j) (by omega)
    have hnd_lo0 : nodeLo0 (seeds.getD (4*ow+j) 0)=W (seeds.getD (4*ow+j) 0).toNat:=by
      apply IS;simp [nodeLo0,BitVec.extractLsb'_toNat]
    have hnd_lo1 : nodeLo1 (seeds.getD (4*ow+j) 0)=W ((seeds.getD (4*ow+j) 0).toNat / 2 ^ 64):=by
      apply IS;simp [nodeLo1,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    have hnd_hi : nodeHiBit (seeds.getD (4*ow+j) 0)=0:=qlJ hlt
    have hidx : 0x50000+16*(4*ow+j)=0x50000+64*ow+16*j:=by omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [qlm]
      rw [qlh hm1 (by omega) (by simp;omega),← hidx,w0,hnd_lo0]
    · dsimp only [qlm]
      rw [qlh hm1 (by omega) (by simp;omega),← hidx,← IU (0x50000+16*(4*ow+j)) 8,w1,hnd_lo1]
    · dsimp only [qlm,CL.flag,qlx,ql6]
      change 0#64=BitVec.ofNat 64 (nodeHiBit (seeds.getD (4*ow+j) 0))
      rw [hnd_hi]
  have henv1 : Env t1 gd 14 ow dst 1:=by
    have hmem_at : ∀ a,t1.getMem a=memEval s bR14.res.st.mem a:=fun _ => rfl
    refine ⟨ro_frame hm1 (fun n hn => by unfold Survive.RO_FOLD_ODD at hn;simp;omega) hro,
      fun j hj => by
        have hlen:=qlk gd 14 ow
        rw [← hdigs j hj,show ADDR_BGS_DIGS=W 0x1240 from rfl,IU]
        exact qlh hm1 (by omega) (by simp;omega),
      (qlh hm1 (by decide) (by simp)).trans m0,
      (qlh hm1 (by decide) (by simp)).trans m1,
      (qlh hm1 (by decide) (by simp)).trans m2,
      (qlh hm1 (by decide) (by simp)).trans m3,
      by rw [hmem_at];simp [bR14.res,memEval,Addr.eval,E.eval,h5],
      by rw [hmem_at];simp [bR14.res,memEval,Addr.eval,E.eval,h5];rfl⟩
  exact ⟨t1,hs0,by ev [t1,bR14.res];decide,hok14,hrg14,hin14,henv1,f1⟩
theorem ql0 (hc : HJ im 0x5a98 ownerCode) {gd : GoodDigest} {seeds : List Node} {ow dst : Nat}
   (how : ow < nOwners gd.pos.U 14)
   (hro : Survive.RodataAt s) (hdigs : OwnerDigs s gd 14 ow) (hsd : SeedsAt s seeds)
   (hpc : s.pc=pcO 49) (h5 : s.getReg .x5=0x4000#64) (h8 : s.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow))
   (h11 : s.getReg .x11=W ow) (h13 : s.getReg .x13=(if decide (ow=gd.owner 14) then W (gd.ch.leaf 14) else -1))
   (h15 : s.getReg .x15=W (Survive.roundCap gd.pos.U ow 14))
   (m0 : s.getMem 0x4500#64=W 14) (m1 : s.getMem 0x4508#64=W (Survive.roundCap gd.pos.U ow 14))
   (m2 : s.getMem 0x4510#64=(if decide (ow=gd.owner 14) then W (gd.ch.leaf 14) else -1))
   (m3 : s.getMem 0x4518#64=W (ownerBase dst 14 ow)) :
   Run im s (seqM (fun x => ftsChainSaveM gd.pos.U gd.pos.nat 14 ow 2 x ((ownerDigits gd 14 ow).getD 2 0) (seeds.getD (4*ow+x) 0)) 4 0)
     (20+4*(83+21*CodeW.capAt gd.pos.U ow 14 2)+3+4) (4*CodeW.capAt gd.pos.U ow 14 2) fun t lv =>
       lv.length=4∧t.pc=pcO 106∧Env t gd 14 ow dst 1 ∧
       t.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow)∧t.getReg .x9=W 0x5c400∧t.getReg .x21=W 32 ∧
       Arr t 0x5c400 4 (fun j => (lv.getD j 0).1) ∧
       (ow=gd.owner 14→Nd t (slotA 0) (lv.getD (gd.ch.leaf 14) 0).2) ∧
       Fr allClob [hbR,(0x4530,0x4540),(0x5c400,0x5c480),
        if decide (ow=gd.owner 14) then (slotA 0,slotA 0+24) else (0,0)] s t:=by
 obtain ⟨t1,hs0,pt1,hok14,hrg14,hin14,henv1,f1⟩ :=
   ql8 hc how hro hdigs hsd hpc h5 h8 h11 h13 h15 m0 m1 m2 m3
 have hlf_lt : gd.ch.leaf 14 < 4:=qlA gd (by decide)
 have hcl:=ql1 hc hok14 (by dsimp only [qlm];decide) pt1 hrg14 hin14
 dsimp only [qlm,CL.cap,CL.e] at hcl
 have hwr14 : Sub (qlm gd seeds ow).wr [hbR,(0x4530,0x4540),(0x5c400,0x5c480),
     if decide (ow=gd.owner 14) then (slotA 0,slotA 0+24) else (0,0)]:=by
   intro x hx
   simp only [CL.wr,qlm,List.mem_cons,JL,or_false] at hx
   rcases hx with rfl | rfl | rfl
   · exact ⟨hbR,by simp,le_rfl,le_rfl⟩
   · exact ⟨(0x5c400,0x5c480),by simp,le_rfl,le_rfl⟩
   · by_cases hact : ow=gd.owner 14
     · have hs : (if decide (ow=gd.owner 14) then gd.ch.leaf 14 else 2 ^ 64 - 1) < 4:=by
        simp [decide_eq_true hact,hlf_lt]
       simp only [hs,ite_true]
       exact ⟨(slotA 0,slotA 0+24),by simp [decide_eq_true hact],le_rfl,le_rfl⟩
     · have hs : ¬ (if decide (ow=gd.owner 14) then gd.ch.leaf 14 else 2 ^ 64 - 1) < 4:=by
        simp [decide_eq_false hact]
       simp only [hs,ite_false]
       exact ⟨(0,0),by simp [decide_eq_false hact],le_rfl,le_rfl⟩
 refine (Run.steps hs0 le_rfl (Run.andThen (c:=3+4) hcl fun t2 lv ⟨hl2,p2,rg2,f2,arr2,ed2⟩ => ?_)).mono
   (by omega) le_rfl fun _ _ h => h
 have hsD : Steps im t2 3 3 (bD0.res.toState t2):=blk bD0 hc (by decide) p2 trivial
 let t3:=bD0.res.toState t2
 have hx23 : t2.getReg .x23=536929024#64:=rg2.x23.trans (by dsimp only [CL.hdr];decide)
 have p3 : t3.pc=pcO 102:=by ev [t3,bD0.res,hx23];decide
 have hsC : Steps im t3 4 4 (bCLIMB.res.toState t3):=blk bCLIMB hc (by decide) p3 trivial
 let t4:=bCLIMB.res.toState t3
 have f34 : Fr allClob [] t2 t4 :=
   ((frR rfl rfl [] : Fr [.x5] [] t2 t3).weaken (by decide) (by simp [Sub])).trans
     ((frR rfl rfl [] : Fr [.x9, .x21] [] t3 t4).weaken (by decide) (by simp [Sub]))
 have hf1_sub : Sub [(0x4530,0x4540)] [hbR,(0x4530,0x4540),(0x5c400,0x5c480),
     if decide (ow=gd.owner 14) then (slotA 0,slotA 0+24) else (0,0)]:=by
   intro x hx;rw [List.mem_singleton.1 hx];exact ⟨(0x4530,0x4540),by simp,le_rfl,le_rfl⟩
 have fall : Fr allClob [hbR,(0x4530,0x4540),(0x5c400,0x5c480),
     if decide (ow=gd.owner 14) then (slotA 0,slotA 0+24) else (0,0)] s t4 :=
   ((f1.weaken (fun _ h => h) hf1_sub).trans (f2.weaken (fun _ h => h) hwr14)).trans
     (f34.weaken (fun _ h => h) (by simp [Sub]))
 have hcl_far : ∀ n,(Survive.RO_FOLD_ODD≤n∨(0x1240≤n∧n < 0x1260)∨(0x4500≤n∧n < 0x4540)) →
     ∀ x ∈ (qlm gd seeds ow).wr,n < x.1∨x.2≤n:=by
   intro n hn x hx;unfold Survive.RO_FOLD_ODD at hn
   simp only [CL.wr,qlm,List.mem_cons,JL,or_false] at hx
   rcases hx with rfl | rfl | rfl
   · dsimp [hbR];omega
   · omega
   · split_ifs <;> (try unfold slotA) <;> omega
 have henv4 : Env t4 gd 14 ow dst 1 :=
   (henv1.frame f2.2 (fun n hn => hcl_far n (Or.inl hn))
     (fun n h1 h2 => hcl_far n (Or.inr (Or.inl ⟨h1,h2⟩)))
     (fun n h1 h2 => hcl_far n (Or.inr (Or.inr ⟨h1,h2⟩)))).frame f34.2 (by simp) (by simp) (by simp)
 refine ⟨t4,3+4,le_rfl,hsD.trans hsC,hl2,rfl,henv4, ?_,rfl,rfl,
   arr2.frame f34.2 (by decide) (by simp),fun hact => ?_,fall⟩
 · exact (SymState.regsPreserved (clob :=[.x9, .x21]) rfl t3 _ .x8 (by decide)).trans
     ((SymState.regsPreserved (clob :=[.x5]) rfl t2 _ .x8 (by decide)).trans rg2.x8)
 · have hnd:=(ed2 (by dsimp [qlm];simp [decide_eq_true hact,hlf_lt])).frame f34.2 (by unfold slotA;decide) (by simp)
   simp only [decide_eq_true hact,ite_true] at hnd
   exact hnd
theorem owner_run_aux (hc : HJ im 0x5a98 ownerCode)
    {s : F7} {seed : List Node} {gd : GoodDigest} {r src dst ow : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)}
    (henv : OwEnv s seed gd r src dst tops mg) (hr : r < 15) (how : ow < nOwners gd.pos.U r)
    (hbuf : buffers r src dst) (hpc : s.pc=0x5a98#64) (h1 : s.getReg .x1=pc 78)
    (h10 : s.getReg .x10=W r) (h11 : s.getReg .x11=W ow) (h12 : s.getReg .x12=W src)
    (h13 : s.getReg .x13=(if decide (ow=gd.owner r) then W (gd.ch.leaf r) else -1))
    (h14 : s.getReg .x14=W (ownerBase dst r ow)) (h15 : s.getReg .x15=W (Survive.roundCap gd.pos.U ow r))
    (hdigs : OwnerDigs s gd r ow) :
    Run im s (buildOwner seed gd r tops mg ow) 11000 (ownB r) fun t o =>
      t.pc=pc 78∧GB callerClob s t ∧
      GR (owR (decide (ow=gd.owner r)) r (ownerBase dst r ow)
        (ownerBase dst r (ow+1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst ow o∧OwnerDigs t gd r ow:=by
  have hU : gd.pos.U=16∨gd.pos.U=32∨gd.pos.U=64:=by
    unfold HTPos.U;rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsp : s.getReg .x2=0xfa0000#64:=henv.args.sp
  have hsrc : src=0xa0000∨src=0xa8000:=hbuf.1
  have hoff:=off_le r hr
  have hedEq:=edgeCount_eq r
  obtain ⟨hob8,hobLo,hobStep,hobHi,hdstHi⟩:=qlp hr how hbuf
  obtain ⟨t0,sE0,p0,sp0,x5_0,x8_0,x10_0,x11_0,x12_0,x13_0,x14_0,x15_0,
    m0_r,m0_cap,m0_lf,m0_dst,sav0,f0⟩ :=
    entry_run hc hr how hpc hsp henv.dig.pos h10 h11 h12 h13 h14 h15
  have hro0 : Survive.RodataAt t0 :=
    ro_frame f0.2 (fun n hn => by unfold Survive.RO_FOLD_ODD at hn;simp;omega) henv.ro
  have hdig0 : OwnerDigs t0 gd r ow:=fun j hj => by
    have hlen:=qlk gd r ow
    rw [← hdigs j hj,show ADDR_BGS_DIGS=W 0x1240 from rfl,IU]
    exact qlh f0.2 (by omega) (by simp;omega)
  have hf0_sub : Sub [(0x4500,0x4520),(0xf9ff98,0xfa0000)] (qli (decide (ow=gd.owner r)) r dst ow):=by
    intro x hx;simp at hx;rcases hx with rfl | rfl
    · exact ⟨(0x4500,0x4540),by simp [qli],le_rfl,by omega⟩
    · exact ⟨(0xf9ff98,0xfa0000),by simp [qli],le_rfl,le_rfl⟩
  have hfinish_climb : ∀ {u : F7} {lv : List (Node × Node)} {res : List Node × List Node},
      u.pc=pcO 213 →
      Fr allClob (qli (decide (ow=gd.owner r)) r dst ow) s u →
      Saved s u →
      res.1.length=(if r=0 then 16 else 2) →
      Arr u (ownerBase dst r ow) (if r=0 then 16 else 2) (fun j => res.1.getD j 0) →
      res.2.length=edgeCount r (roundL r) →
      (ow=gd.owner r → ∀ j < edgeCount r (roundL r),Nd u (slotA (1+edgeStart r+j)) (res.2.getD j 0)) →
      (ow=gd.owner r→ r=14→Nd u (slotA 0) (lv.getD (gd.ch.leaf r) 0).2) →
      ∃ t,Steps im u 14 14 t ∧
        t.pc=pc 78∧GB callerClob s t ∧
        GR (owR (decide (ow=gd.owner r)) r (ownerBase dst r ow)
          (ownerBase dst r (ow+1)) (s.getReg .x2).toNat) s t ∧
        OwnOut t gd r dst ow ((List.range (if r=0 then 8 else 1)).map fun i => (res.1.getD (2*i) 0,res.1.getD (2*i+1) 0),
          (lv.getD (gd.ch.leaf r) 0).2,res.2) ∧
        OwnerDigs t gd r ow:=by
    intro u lv res pu fu savu _ harru hel_len hedu hgu
    obtain ⟨t,sEX,pt,rt,mt⟩:=qmb hc pu ((fu.1 .x2 (by decide)).trans hsp) h1 fu.1 savu
    have hmem_ow : GR (qli (decide (ow=gd.owner r)) r dst ow) s t :=
      fun a ha => (mt a).trans (fu.2 a ha)
    refine ⟨t,sEX,pt,rt, ?_, ?_, ?_⟩
    · rw [hsp];exact qlN hmem_ow
    · refine ⟨by simp [ownerPairs], ?_,fun hact => ⟨fun hr14 => ?_,fun j hj => ?_⟩,hel_len⟩
      · have ht:=qlX harru
        intro j hj;obtain ⟨a,b⟩:=ht j hj
        exact ⟨NodeAt.same mt a,NodeAt.same mt b⟩
      · rw [qlE];exact (hgu hact hr14).frame (frame_of_eq mt) (by unfold slotA;decide) (by simp)
      · rw [qlE];exact (hedu hact j hj).frame (frame_of_eq mt) (by unfold slotA;omega) (by simp)
    · intro j hj
      have hlen:=qlk gd r ow
      rw [← hdigs j hj,show ADDR_BGS_DIGS=W 0x1240 from rfl,IU]
      exact qlh hmem_ow (by omega) (qlH hr how hbuf _ (by omega) (by omega))
  obtain ⟨hB14,hB0,hB1,hBm⟩:=qlY gd.pos.U ow r
  unfold buildOwner ftsOwnerM
  by_cases hr14 : r=14
  · subst hr14
    rw [if_pos rfl] at p0
    have hsd0 : SeedsAt t0 seed:=fun j hj => by
      obtain ⟨⟨w0,w1⟩,hlt⟩:=henv.sd rfl j hj
      refine ⟨⟨(qlh f0.2 (by omega) (by simp;omega)).trans w0, ?_⟩,hlt⟩
      rw [IU];exact (qlh f0.2 (by omega) (by simp;omega)).trans (by rwa [IU] at w1)
    have hlv:=ql0 hc how hro0 hdig0 hsd0 p0 x5_0 x8_0 x11_0 x13_0 x15_0 m0_r m0_cap m0_lf m0_dst
    simp only [ftsLeavesM,ite_true]
    obtain ⟨hK,hB⟩:=hB14 rfl
    refine (Run.steps sE0 le_rfl (Run.bind hlv (K':=qlv gd.pos.U ow 14 2+14) (B':=qlw gd.pos.U ow 14 2)
      fun t1 lv ⟨hl1,p1,env1,x8_1,x9_1,x21_1,arr1,gu1,f1⟩ => ?_)).mono (by omega) (by omega) fun _ _ h => h
    have hin1 : ∀ j < 2 ^ 2,Nd t1 (0x5c400+32*j) ((lv.map Prod.fst).getD j 0):=fun j hj => by
      have hj' : j < lv.length:=by omega
      have hget : (lv.map Prod.fst).getD j 0=(lv.getD j 0).1:=by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']
      rw [hget];exact arr1 j hj
    have hcl:=qlD hc (by decide : 14 < 15) how hbuf 2 (lv.map Prod.fst) t1 0x5c400 32
      (by decide) (by decide) (fun h => by omega) p1 env1 x8_1 x9_1 x21_1
      (by decide) (by decide) le_rfl (by decide) (fun _ => Or.inl (by omega)) hin1
    refine (Run.bind hcl (K':=14) (B':=0) fun t2 res ⟨p2,f2,hl2,arr2,el2,ed2⟩ => ?_).mono
      le_rfl (by omega) fun _ _ h => h
    have hf1_sub : Sub [hbR,(0x4530,0x4540),(0x5c400,0x5c480),
        if decide (ow=gd.owner 14) then (slotA 0,slotA 0+24) else (0,0)]
        (qli (decide (ow=gd.owner 14)) 14 dst ow):=by
      intro x hx;simp at hx;rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hbR,by simp [qli],le_rfl,le_rfl⟩
      · exact ⟨(0x4500,0x4540),by simp [qli],by omega,le_rfl⟩
      · exact ⟨(0x5c200,0x5c600),by simp [qli],by omega,by omega⟩
      · split_ifs with ha
        · exact ⟨(slotA 0,slotA 0+24),by simp [qli,ha],le_rfl,le_rfl⟩
        · exact ⟨(0,0),by simp [qli,ha],le_rfl,le_rfl⟩
    have fall : Fr allClob (qli (decide (ow=gd.owner 14)) 14 dst ow) s t2 :=
      ((f0.weaken (fun _ h => h) hf0_sub).trans (f1.weaken (fun _ h => h) hf1_sub)).trans
        (f2.weaken (fun _ h => h) (qlo _ 14 dst ow))
    have sav2 : Saved s t2 :=
      (sav0.frame f1.2 (fun n h1 h2 x hx => by
        simp [hbR] at hx;rcases hx with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · split_ifs <;> (try unfold slotA) <;> omega)).frame f2.2
        (qlq (by decide) how hbuf)
    have hgu2 : ow=gd.owner 14→14=14→Nd t2 (slotA 0) (lv.getD (gd.ch.leaf 14) 0).2:=fun hact _ =>
      (gu1 hact).frame f2.2 (by unfold slotA;decide) (by
        intro x hx;simp only [qll,List.mem_cons,JL,or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · dsimp [hbR];unfold slotA;omega
        · unfold slotA;omega
        · unfold slotA;omega
        · unfold slotA;omega
        · split_ifs <;> (try unfold slotA edgeStart ftsEdgeOff) <;> omega)
    obtain ⟨t3,sEX,hres⟩:=hfinish_climb p2 fall sav2 hl2 arr2 el2 ed2 hgu2
    exact Run.steps sEX le_rfl (Run.ret hres)
  · rw [if_neg hr14] at p0
    have hsE1 : Steps im t0 1 1 (bE1.res.toState t0):=blk bE1 hc (by decide) p0 trivial
    let t1:=bE1.res.toState t0
    have fE1 : Fr [] [] t0 t1:=frR rfl rfl _
    have x5_1 : t1.getReg .x5=0x4000#64:=(fE1.1 .x5 (by simp)).trans x5_0
    have x8_1 : t1.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow):=(fE1.1 .x8 (by simp)).trans x8_0
    have x10_1 : t1.getReg .x10=W r:=(fE1.1 .x10 (by simp)).trans x10_0
    have x11_1 : t1.getReg .x11=W ow:=(fE1.1 .x11 (by simp)).trans x11_0
    have x12_1 : t1.getReg .x12=W src:=(fE1.1 .x12 (by simp)).trans x12_0
    have p1 : t1.pc=if r=0 then pcO 69 else pcO 25:=by
      ev [t1,bE1.res,x10_0]
      by_cases h : r=0
      · subst h;decide
      · rw [if_neg h,if_neg (by rw [beq_iff_eq,ofNat_inj (by omega) (by decide)];exact h)];rfl
    by_cases hr0 : r=0
    · subst hr0
      rw [if_pos rfl] at p1
      have hsR0 : Steps im t1 9 9 (bR0.res.toState t1):=blk bR0 hc (by decide) p1 (by
        ev [bR0.res,x5_1];decide)
      let t2:=bR0.res.toState t1
      have hm2 : GR [(0x4530,0x4540)] t1 t2:=by
        intro x hx;have h1:=hx _ (List.mem_singleton.mpr rfl);dsimp only at h1
        have hne (a : Word) (ha : 0x4530≤a.toNat∧a.toNat < 0x4540) : x≠a:=by rintro rfl;omega
        rw [show t2.getMem x=memEval t1 bR0.res.st.mem x from rfl,memEval_eq_of_ne]
        intro kv hkv;simp only [bR0.res,List.mem_cons,JL,or_false] at hkv
        rcases hkv with rfl | rfl <;> simp only [Addr.eval,E.eval,x5_1] <;> exact hne _ (by decide)
      have f2 : Fr allClob [(0x4530,0x4540)] t1 t2:=⟨HX rfl t1 _,hm2⟩
      have hmem2 : ∀ a,t2.getMem a=memEval t1 bR0.res.st.mem a:=fun _ => rfl
      have henv2 : Env t2 gd 0 ow dst 3 :=
        ⟨ro_frame hm2 (fun n hn => by unfold Survive.RO_FOLD_ODD at hn;simp;omega) hro0,
         fun j hj => by
           have hlen:=qlk gd 0 ow
           rw [← hdig0 j hj,show ADDR_BGS_DIGS=W 0x1240 from rfl,IU]
           exact qlh hm2 (by omega) (by simp;omega),
         (qlh hm2 (by decide) (by simp)).trans m0_r,
         (qlh hm2 (by decide) (by simp)).trans m0_cap,
         (qlh hm2 (by decide) (by simp)).trans m0_lf,
         (qlh hm2 (by decide) (by simp)).trans m0_dst,
         by rw [hmem2];simp [bR0.res,memEval,Addr.eval,E.eval,x5_1],
         by rw [hmem2];simp [bR0.res,memEval,Addr.eval,E.eval,x5_1];rfl⟩
      obtain ⟨htlen,htops⟩:=henv.tp.resolve_left (by decide)
      have hm02 : GR [(0x4500,0x4540),(0xf9ff98,0xfa0000)] s t2:=by
        have h0a : GR [(0x4500,0x4540),(0xf9ff98,0xfa0000)] s t0 :=
          MemEqOutside.sub f0.2 fun x hx => by
            simp only [List.mem_cons,JL,or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨(0x4500,0x4540),by simp,le_rfl,by omega⟩
            · exact ⟨(0xf9ff98,0xfa0000),by simp,le_rfl,le_rfl⟩
        have h0b : GR [(0x4500,0x4540),(0xf9ff98,0xfa0000)] t0 t1 :=
          MemEqOutside.sub fE1.2 (by simp [Sub])
        have h0c : GR [(0x4500,0x4540),(0xf9ff98,0xfa0000)] t1 t2 :=
          MemEqOutside.sub hm2 fun x hx => by
            rw [List.mem_singleton.1 hx]
            exact ⟨(0x4500,0x4540),by simp,by omega,le_rfl⟩
        exact (h0a.trans h0b).trans h0c
      have htops2 : TopsAt t2 src tops:=tops_frame hm02
        (by omega) (by rw [htlen];exact (nOwners_cap gd.pos 1).1)
        (fun n h1 h2 x hx => by simp at hx;rcases hx with rfl | rfl <;> omega) htops
      have hml:=qml hc (pos:=gd.pos.nat) hU how hsrc htlen htops2 rfl
        (by ev [t2,bR0.res,x8_1]) (by ev [t2,bR0.res,x12_1])
        (by ev [t2,bR0.res,x11_1,show (4#64).toNat % 64=4 from rfl,shl_nat];congr 1;omega)
        rfl rfl
      simp only [ftsLeavesM,show (0 : Nat)≠14 by decide,show ¬ 1≤(0 : Nat) by decide,ite_false]
      obtain ⟨hK,hB⟩:=hB0 rfl
      refine (Run.steps ((sE0.trans hsE1).trans hsR0) le_rfl (Run.bind hml (K':=4+qlv gd.pos.U ow 0 4+14)
        (B':=qlw gd.pos.U ow 0 4) fun t3 lv ⟨hl3,p3,x8_3,arr3,f3⟩ => ?_)).mono
        (by omega) (by omega) fun _ _ h => h
      have hsC : Steps im t3 4 4 (bCLIMB.res.toState t3):=blk bCLIMB hc (by decide) p3 trivial
      let t4:=bCLIMB.res.toState t3
      have f4 : Fr [.x9, .x21] [] t3 t4:=frR rfl rfl _
      have henv4 : Env t4 gd 0 ow dst 3 :=
        (henv2.frame f3.2 (fun n hn => by unfold Survive.RO_FOLD_ODD at hn;simp [hbR];omega)
          (fun n h1 h2 => by simp [hbR];omega) (fun n h1 h2 => by simp [hbR];omega)).frame
          f4.2 (by simp) (by simp) (by simp)
      have hin4 : ∀ j < 2 ^ 4,Nd t4 (0x5c400+32*j) ((lv.map Prod.fst).getD j 0):=fun j hj => by
        have hj' : j < lv.length:=by omega
        have hget : (lv.map Prod.fst).getD j 0=(lv.getD j 0).1:=by
          simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']
        rw [hget];exact (arr3 j hj).frame f4.2 (by omega) (by simp)
      have hcl:=qlD hc (by decide : 0 < 15) how hbuf 4 (lv.map Prod.fst) t4 0x5c400 32
        (by decide) (by decide) (fun _ => rfl) rfl henv4 ((f4.1 .x8 (by decide)).trans x8_3) rfl rfl
        (by decide) (by decide) le_rfl (by decide) (fun _ => Or.inl (by omega)) hin4
      refine (Run.steps hsC le_rfl (Run.bind hcl (K':=14) (B':=0) fun t5 res ⟨p5,f5,hl5,arr5,el5,ed5⟩ => ?_)).mono
        (by omega) (by omega) fun _ _ h => h
      have hf2_sub : Sub [(0x4530,0x4540)] (qli (decide (ow=gd.owner 0)) 0 dst ow):=by
        intro x hx;rw [List.mem_singleton.1 hx];exact ⟨(0x4500,0x4540),by simp [qli],by omega,le_rfl⟩
      have hf3_sub : Sub [hbR,(0x5c400,0x5c600)] (qli (decide (ow=gd.owner 0)) 0 dst ow):=by
        intro x hx;simp at hx;rcases hx with rfl | rfl
        · exact ⟨hbR,by simp [qli],le_rfl,le_rfl⟩
        · exact ⟨(0x5c200,0x5c600),by simp [qli],by omega,le_rfl⟩
      have fall : Fr allClob (qli (decide (ow=gd.owner 0)) 0 dst ow) s t5 :=
        ((((f0.weaken (fun _ h => h) hf0_sub).trans (fE1.weaken (by decide) (by simp [Sub]))).trans
          (f2.weaken (fun _ h => h) hf2_sub)).trans
          ((f3.weaken (fun _ h => h) hf3_sub).trans (f4.weaken (by decide) (by simp [Sub])))).trans
          (f5.weaken (fun _ h => h) (qlo _ 0 dst ow))
      have sav5 : Saved s t5 :=
        ((((sav0.frame fE1.2 (by simp)).frame hm2 (fun n h1 h2 => by simp;omega)).frame
          f3.2 (fun n h1 h2 => by simp [hbR];omega)).frame f4.2 (by simp)).frame
          f5.2 (qlq (by decide) how hbuf)
      obtain ⟨t6,sEX,hres⟩:=hfinish_climb p5 fall sav5 hl5 arr5 el5 ed5 (fun _ h => absurd h (by decide))
      exact Run.steps sEX le_rfl (Run.ret hres)
    · rw [if_neg hr0] at p1
      have hsE2 : Steps im t1 2 2 (bE2.res.toState t1):=blk bE2 hc (by decide) p1 trivial
      let t2:=bE2.res.toState t1
      have fE2 : Fr [.x6] [] t1 t2:=frR rfl rfl _
      have x5_2 : t2.getReg .x5=0x4000#64:=(fE2.1 .x5 (by decide)).trans x5_1
      have x8_2 : t2.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow):=(fE2.1 .x8 (by decide)).trans x8_1
      have x11_2 : t2.getReg .x11=W ow:=(fE2.1 .x11 (by decide)).trans x11_1
      have p2 : t2.pc=if r=1 then pcO 27 else pcO 36:=by
        ev [t2,bE2.res,x10_1]
        by_cases h : r=1
        · subst h;decide
        · rw [if_neg h,if_pos (by rw [bne_iff_ne,ne_eq,ofNat_inj (by omega) (by decide)];exact h)];rfl
      have hr1_le : 1≤r:=by omega
      simp only [ftsLeavesM,hr14,hr1_le,ite_true,ite_false,pure_bind]
      by_cases hr1 : r=1
      · subst hr1
        rw [if_pos rfl] at p2
        have hsE3 : Steps im t2 9 9 (bE3.res.toState t2):=blk bE3 hc (by decide) p2 trivial
        let t3:=bE3.res.toState t2
        have fE3 : Fr [.x6, .x7, .x28] [] t2 t3:=frR rfl rfl _
        have x5_3 : t3.getReg .x5=0x4000#64:=(fE3.1 .x5 (by decide)).trans x5_2
        have x8_3 : t3.getReg .x8=W (bgsWord1 gd.pos.nat 0 ow):=(fE3.1 .x8 (by decide)).trans x8_2
        have x6_3 : t3.getReg .x6=3#64:=rfl
        have hsMC : Steps im t3 9 9 (bMIDC.res.toState t3):=blk bMIDC hc (by decide) rfl (by
          ev [bMIDC.res,x5_3];decide)
        let t4:=bMIDC.res.toState t3
        have hm4 : GR [(0x4530,0x4540)] t3 t4:=by
          intro x hx;have h1:=hx _ (List.mem_singleton.mpr rfl);dsimp only at h1
          have hne (a : Word) (ha : 0x4530≤a.toNat∧a.toNat < 0x4540) : x≠a:=by rintro rfl;omega
          rw [show t4.getMem x=memEval t3 bMIDC.res.st.mem x from rfl,memEval_eq_of_ne]
          intro kv hkv;simp only [bMIDC.res,List.mem_cons,JL,or_false] at hkv
          rcases hkv with rfl | rfl <;> simp only [Addr.eval,E.eval,x5_3] <;> exact hne _ (by decide)
        have f4 : Fr allClob [(0x4530,0x4540)] t3 t4:=⟨HX rfl t3 _,hm4⟩
        have hmem4 : ∀ a,t4.getMem a=memEval t3 bMIDC.res.st.mem a:=fun _ => rfl
        have how512 : ow < 512:=lt_of_lt_of_le how (nOwners_cap gd.pos 1).1
        have hgrp : t3.getReg .x7=W (smGroup 1 ow 0):=by
          ev [t3,bE3.res,x11_2,show (4#64).toNat % 64=4 from rfl,show (8#64).toNat % 64=8 from rfl,
            show (9#64).toNat % 64=9 from rfl,shl_nat,qlF,shr_nat 8 (show ow < 2 ^ 64 by omega),IU]
          have:=qlu (ow:=ow) (x:=0) (by decide)
          rw [this];congr 1;omega
        have hln : t3.getReg .x28=W (smLaneAt 1 ow):=by
          ev [t3,bE3.res,x11_2,show (5#64).toNat % 64=5 from rfl,shr_nat 5 (show ow < 2 ^ 64 by omega),qma]
          unfold smLaneAt CodeW.lane1;simp only [ite_true]
        let inp1:=0xb0000+256*smGroup 1 ow 0+32*smLaneAt 1 ow
        have hx9_4 : t4.getReg .x9=W inp1:=by
          ev [t4,bMIDC.res,hgrp,hln,show (8#64).toNat % 64=8 from rfl,show (5#64).toNat % 64=5 from rfl,
            shl_nat,IU]
          dsimp [inp1];congr 1;omega
        have henv4 : Env t4 gd 1 ow dst 3 :=
          ⟨ro_frame hm4 (fun n hn => by unfold Survive.RO_FOLD_ODD at hn;simp;omega) hro0,
           fun j hj => by
             have hlen:=qlk gd 1 ow
             rw [← hdig0 j hj,show ADDR_BGS_DIGS=W 0x1240 from rfl,IU]
             exact qlh hm4 (by omega) (by simp;omega),
           (qlh hm4 (by decide) (by simp)).trans m0_r,
           (qlh hm4 (by decide) (by simp)).trans m0_cap,
           (qlh hm4 (by decide) (by simp)).trans m0_lf,
           (qlh hm4 (by decide) (by simp)).trans m0_dst,
           by rw [hmem4];simp [bMIDC.res,memEval,Addr.eval,E.eval,x5_3,x6_3],
           by rw [hmem4];simp [bMIDC.res,memEval,Addr.eval,E.eval,x5_3,x6_3];rfl⟩
        have hrl1_15:=round1_lookup hU how (by decide : 15 < 16)
        have hin4 : ∀ j < 2 ^ 4,Nd t4 (inp1+256*j)
            ((((List.range (2 ^ roundL 1)).map fun x => ((mg.getD (smGroup 1 ow x) []).getD (smLaneAt 1 ow) 0,(0 : Node))).map Prod.fst).getD j 0):=by
          intro j hj
          have hrl_j:=round1_lookup hU how hj
          have hrow:=henv.row (by decide) (by decide) (smGroup 1 ow j) (by rw [henv.len];exact hrl_j.1) (smLaneAt 1 ow) hrl_j.2.2.2.1
          rw [qlE] at hrow
          have haddr_j : inp1+256*j=0xb0000+256*smGroup 1 ow j+32*smLaneAt 1 ow:=by
            have:=qlu (ow:=ow) (x:=j) hj
            have h0:=qlu (ow:=ow) (x:=0) (by decide)
            dsimp [inp1];omega
          rw [haddr_j]
          have hj' : j < 16:=by omega
          have hget : ((((List.range (2 ^ roundL 1)).map fun x => ((mg.getD (smGroup 1 ow x) []).getD (smLaneAt 1 ow) 0,(0 : Node))).map Prod.fst).getD j 0) =
              (mg.getD (smGroup 1 ow j) []).getD (smLaneAt 1 ow) 0:=by
            simp [List.getD_eq_getElem?_getD,roundL,List.getElem?_range hj']
          rw [hget]
          exact (hrow.frame f0.2 (by omega) (by simp;omega)).frame hm4 (by omega) (by simp;omega)
        have hsm15 : smGroup 1 ow 0+15=smGroup 1 ow 15:=by
          have:=qlu (ow:=ow) (x:=15) (by decide)
          have h0:=qlu (ow:=ow) (x:=0) (by decide);omega
        have hcl:=qlD hc (by decide : 1 < 15) how hbuf 4 _ t4 inp1 256
          (by decide) (by decide) (fun h => by omega) rfl henv4
          (by ev [t4,bMIDC.res,x8_3]) hx9_4 rfl
          (by dsimp [inp1];omega) (by decide) (by dsimp [inp1];omega)
          (by dsimp [inp1];omega) (fun h => by omega) hin4
        obtain ⟨hK,hB⟩:=hB1 rfl
        refine (Run.steps (((sE0.trans hsE1).trans hsE2).trans (hsE3.trans hsMC)) le_rfl
          (Run.bind hcl (K':=14) (B':=0) fun t5 res ⟨p5,f5,hl5,arr5,el5,ed5⟩ => ?_)).mono
          (by omega) (by omega) fun _ _ h => h
        have hf4_sub : Sub [(0x4530,0x4540)] (qli (decide (ow=gd.owner 1)) 1 dst ow):=by
          intro x hx;rw [List.mem_singleton.1 hx];exact ⟨(0x4500,0x4540),by simp [qli],by omega,le_rfl⟩
        have fall : Fr allClob (qli (decide (ow=gd.owner 1)) 1 dst ow) s t5 :=
          (((((f0.weaken (fun _ h => h) hf0_sub).trans (fE1.weaken (by decide) (by simp [Sub]))).trans
            (fE2.weaken (by decide) (by simp [Sub]))).trans
            ((fE3.weaken (by decide) (by simp [Sub])).trans (f4.weaken (fun _ h => h) hf4_sub)))).trans
            (f5.weaken (fun _ h => h) (qlo _ 1 dst ow))
        have sav5 : Saved s t5 :=
          (sav0.frame hm4 (fun n h1 h2 => by simp;omega)).frame f5.2 (qlq (by decide) how hbuf)
        obtain ⟨t6,sEX,hres⟩:=hfinish_climb p5 fall sav5 hl5 arr5 el5 ed5 (fun _ h => absurd h (by decide))
        exact Run.steps sEX le_rfl (Run.ret hres)
      · rw [if_neg hr1] at p2
        have hr2 : 2≤r:=by omega
        have hr14' : r < 14:=by omega
        have hsM2 : Steps im t2 13 13 (bMID2.res.toState t2):=blk bMID2 hc (by decide) p2 (by
          ev [bMID2.res,x5_2];decide)
        let t4:=bMID2.res.toState t2
        have hm4 : GR [(0x4530,0x4540)] t2 t4:=by
          intro x hx;have h1:=hx _ (List.mem_singleton.mpr rfl);dsimp only at h1
          have hne (a : Word) (ha : 0x4530≤a.toNat∧a.toNat < 0x4540) : x≠a:=by rintro rfl;omega
          rw [show t4.getMem x=memEval t2 bMID2.res.st.mem x from rfl,memEval_eq_of_ne]
          intro kv hkv;simp only [bMID2.res,List.mem_cons,JL,or_false] at hkv
          rcases hkv with rfl | rfl <;> simp only [Addr.eval,E.eval,x5_2] <;> exact hne _ (by decide)
        have f4 : Fr allClob [(0x4530,0x4540)] t2 t4:=⟨HX rfl t2 _,hm4⟩
        have hmem4 : ∀ a,t4.getMem a=memEval t2 bMID2.res.st.mem a:=fun _ => rfl
        have how512 : ow < 512:=lt_of_lt_of_le how (by
          have:=(nOwners_cap gd.pos r).1;unfold nCap at this;rwa [if_neg (by omega)] at this)
        let inpM:=0xb0000+256*smGroup r ow 0+32*smLaneAt r ow
        have hx9_4 : t4.getReg .x9=W inpM:=by
          ev [t4,bMID2.res,x11_2,show (3#64).toNat % 64=3 from rfl,show (6#64).toNat % 64=6 from rfl,
            show (8#64).toNat % 64=8 from rfl,show (5#64).toNat % 64=5 from rfl,
            shl_nat,qlF,shr_nat 6 (show ow < 2 ^ 64 by omega),IU]
          have h0:=(qlt hr2 hr14' (ow:=ow) (x:=0) (by decide)).1
          dsimp [inpM];rw [h0];unfold smLaneAt smLane;rw [if_neg hr1];congr 1;omega
        have henv4 : Env t4 gd r ow dst 2 :=
          ⟨ro_frame hm4 (fun n hn => by unfold Survive.RO_FOLD_ODD at hn;simp;omega) hro0,
           fun j hj => by
             have hlen:=qlk gd r ow
             rw [← hdig0 j hj,show ADDR_BGS_DIGS=W 0x1240 from rfl,IU]
             exact qlh hm4 (by omega) (by simp;omega),
           (qlh hm4 (by decide) (by simp)).trans m0_r,
           (qlh hm4 (by decide) (by simp)).trans m0_cap,
           (qlh hm4 (by decide) (by simp)).trans m0_lf,
           (qlh hm4 (by decide) (by simp)).trans m0_dst,
           by rw [hmem4];simp [bMID2.res,memEval,Addr.eval,E.eval,x5_2],
           by rw [hmem4];simp [bMID2.res,memEval,Addr.eval,E.eval,x5_2,roundL,show ¬ r≤1 by omega,hr14']⟩
        have hln8 : smLaneAt r ow < 8:=by unfold smLaneAt smLane;rw [if_neg hr1];omega
        have hmg_len : mg.length=512:=by rw [henv.len];unfold smGroups;rw [if_neg hr1,if_pos ⟨hr2,hr14'⟩]
        have hin4 : ∀ j < 2 ^ 3,Nd t4 (inpM+256*j)
            ((((List.range (2 ^ roundL r)).map fun x => ((mg.getD (smGroup r ow x) []).getD (smLaneAt r ow) 0,(0 : Node))).map Prod.fst).getD j 0):=by
          intro j hj
          obtain ⟨hge,hglt⟩:=qlt hr2 hr14' (ow:=ow) hj
          have h0:=(qlt hr2 hr14' (ow:=ow) (x:=0) (by decide)).1
          have hrow:=henv.row hr1_le hr14' (smGroup r ow j) (by rw [hmg_len];exact hglt) (smLaneAt r ow) hln8
          rw [qlE] at hrow
          have haddr_j : inpM+256*j=0xb0000+256*smGroup r ow j+32*smLaneAt r ow:=by
            dsimp [inpM];omega
          rw [haddr_j]
          have hj' : j < 8:=by omega
          have hget : ((((List.range (2 ^ roundL r)).map fun x => ((mg.getD (smGroup r ow x) []).getD (smLaneAt r ow) 0,(0 : Node))).map Prod.fst).getD j 0) =
              (mg.getD (smGroup r ow j) []).getD (smLaneAt r ow) 0:=by
            simp [List.getD_eq_getElem?_getD,roundL,show ¬ r≤1 by omega,hr14',List.getElem?_range hj']
          rw [hget]
          exact (hrow.frame f0.2 (by omega) (by simp;omega)).frame hm4 (by omega) (by simp;omega)
        have hsm7:=(qlt hr2 hr14' (ow:=ow) (x:=7) (by decide))
        have hsm0:=(qlt hr2 hr14' (ow:=ow) (x:=0) (by decide)).1
        have hrl3 : roundL r=3:=by unfold roundL;rw [if_neg (by omega),if_pos hr14']
        have hcl:=qlD hc hr how hbuf 3 _ t4 inpM 256
          (by decide) (by omega) (fun h => by omega) rfl henv4
          (by ev [t4,bMID2.res,x8_2]) hx9_4 rfl
          (by dsimp [inpM];omega) (by decide) (by dsimp [inpM];omega)
          (by dsimp [inpM];omega) (fun h => by omega) hin4
        rw [← hrl3] at hcl
        obtain ⟨hK,hB⟩:=hBm hr2 hr14'
        rw [← hrl3] at hK hB
        refine (Run.steps (((sE0.trans hsE1).trans hsE2).trans hsM2) le_rfl
          (Run.bind hcl (K':=14) (B':=0) fun t5 res ⟨p5,f5,hl5,arr5,el5,ed5⟩ => ?_)).mono
          (by omega) (by omega) fun _ _ h => h
        have hf4_sub : Sub [(0x4530,0x4540)] (qli (decide (ow=gd.owner r)) r dst ow):=by
          intro x hx;rw [List.mem_singleton.1 hx];exact ⟨(0x4500,0x4540),by simp [qli],by omega,le_rfl⟩
        have fall : Fr allClob (qli (decide (ow=gd.owner r)) r dst ow) s t5 :=
          ((((f0.weaken (fun _ h => h) hf0_sub).trans (fE1.weaken (by decide) (by simp [Sub]))).trans
            (fE2.weaken (by decide) (by simp [Sub]))).trans (f4.weaken (fun _ h => h) hf4_sub)).trans
            (f5.weaken (fun _ h => h) (qlo _ r dst ow))
        have sav5 : Saved s t5 :=
          (sav0.frame hm4 (fun n h1 h2 => by simp;omega)).frame f5.2 (qlq hr how hbuf)
        obtain ⟨t6,sEX,hres⟩:=hfinish_climb p5 fall sav5 hl5 arr5 el5 ed5 (fun _ h => absurd h hr14)
        exact Run.steps sEX le_rfl (Run.ret hres)
end RvsOwn
theorem owner_run {im : Image} (h : HJ im 0x5a98 ownerCode) : OwnerRun im:=by
 intro s seed gd r src dst i tops mg henv hr hi hbuf hpc h1 h10 h11 h12 h13 h14 h15 hdigs
 refine (RvsOwn.owner_run_aux h henv hr hi hbuf hpc h1 h10 h11 h12 h13 h14 h15 hdigs).conseq le_rfl ?_
 rintro t o c ⟨⟨p,rg,mm,out,digs⟩,hc1,hc2⟩ _
 exact ⟨p,rg,mm,out,digs,hc1,hc2⟩
theorem owner_merge {im : Image} (h : HJ im 0x5a98 ownerCode) :
  HJ im 0x5ed8 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hash_merge_m:=by
 exact RvsOwn.code_sub h 272 20 (by decide)
end ShrincsGolfCandidate.S2769.Machine.FtsSignP
