import ShrincsGolfCandidate.Match.Machine.KgLazy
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
namespace ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.S54Kg
open ShrincsGolfCandidate.S2769.Top
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem _root_.ShrincsGolfCandidate.S2769.Machine.S54Kg.S54NodeK.frameW {nds:List (List Node)} {s t:MachineState} {i rd:Nat} {es:List PEnt}
    (hi:(s54T nds).Nd i)
    (hm:∀ a,S54Own (s54T nds) i a -> ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+32) ->
     t.getMem (W64 a)=s.getMem (W64 a))
    (h:S54NodeK (s54T nds) s i rd es):S54NodeK (s54T nds) t i rd es:=by
 have hr:=h.room
 have hhi:i < 824:=hi.2
 have he:∀ j < es.length,∀ z < 24,
     t.getMem (W64 ((s54T nds).eb i+24*j+z)) =
     s.getMem (W64 ((s54T nds).eb i+24*j+z)):=fun j hj z hz =>
  hm _ (Or.inr ⟨hi,Or.inl ⟨by om,by omega⟩⟩) (by have:=s54_eb_ok nds hi;simp only [Tab.sa,S54_ENT_HI] at *;om)
 have hl:∀ j < es.length,Sr.lw t ((s54T nds).eb i) j=Sr.lw s ((s54T nds).eb i) j :=
  fun j hj => by unfold Sr.lw;rw [he j hj 16 (by om)]
 have hf:∀ f,∀ j < es.length,Sr.fld f t ((s54T nds).eb i) j=Sr.fld f s ((s54T nds).eb i) j :=
  fun f j hj => by unfold Sr.fld;rw [hl j hj]
 have hm_le:=(s54_mod_ok nds hi).2.1
 refine ⟨(hm _ (Or.inl ⟨le_rfl,by omega⟩) (by om)).trans h.cnt,hr,h.le,fun j hj => ?_,
  fun j hj h' => (hf _ j hj).trans (h.nx j hj h'),?_⟩
 · obtain ⟨⟨h1,h2,h3⟩,h4,h5⟩:=h.ents j hj
   exact ⟨⟨(he j hj 0 (by om)).trans h1,(he j hj 8 (by om)).trans h2,h3⟩,by rw [hl j hj];exact h4,h5⟩
 · refine S54Bkts.frameZ (fun j hj => he j hj 16 (by om)) (fun x hx => ?_)
    (fun j hj => (List.mem_range.mp hj).trans_le h.le) h.bk
   exact hm _ (Or.inr ⟨hi,Or.inr (.inl ⟨by om,by change _ < _+8*s54Alloc i;have:x < s54Alloc i:=Nat.lt_of_lt_of_le hx hm_le;omega⟩)⟩)
    (by have:=s54_lb_ok nds hi;simp only [Tab.sa,S54_TAB_LO] at *;om)
theorem jm_read {nds:List (List Node)} {s:MachineState} (hpc:s.pc=S54_PC_ms_read) (hE:SEnv nds s)
    {p c d st j rd n:Nat} {es es':List PEnt} (h1:1 ≤ p) (h2:p < 412) (hc:c=2*p+st % 2) (hd:d=2*p+(st+1) % 2)
    (hA:AtN (s54T nds) s c) (r10:s.getReg .x10=W64 j)
    (hn:s.getMem (W64 (Tab.sa p))=W64 n) (hst:s.getMem (W64 (Tab.sa p+8))=W64 st)
    (hst64:st+1 < 2 ^ 64)
    (hp2:2 ≤ p) (hN:S54NodeK (s54T nds) s c j es) (hj:j < es.length) (hD:S54NodeK (s54T nds) s d rd es') :
    ∃ t k cyc,k ≤ 75 /\ SafeSteps s54KgImage s k cyc t /\ t.pc=s.getReg .x1 &&& ~~~1#64 /\ AtS (s54T nds) t p n /\
     S54NodeK (s54T nds) t c (j+1) es /\ S54NodeK (s54T nds) t d rd es' /\
     t.getMem (W64 (Tab.sa p+8))=W64 (st+1) /\
     WaitAt (s54T nds) t p (st+1) ((inResidue ((s54T nds).bt c) es' (List.range rd) ((es.getD j default).v.toNat % (s54T nds).bt c)).map
      fun k => if (st+1) % 2=1 then (j,k) else (k,j)) /\
     RegsPreserved [.x5,.x6,.x7,.x8,.x9,.x10,.x13,.x14,.x15,.x24,.x25,.x28,.x29,.x30,.x31] s t /\
     (∀ a,a < MEMORY_BYTES -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) -> ¬ (S54Own (s54T nds) c a /\ ¬ (Tab.sa c ≤ a /\ a < Tab.sa c+32)) ->
      ¬ (Tab.sa p+8 ≤ a /\ a < Tab.sa p+32) -> t.getMem (W64 a)=s.getMem (W64 a)) /\
     MemEqOutside (S54Wr (s54T nds)) s t /\
     (∀ a,(s54T nds).ub c ≤ a -> a < (s54T nds).ub c+8*s54Alloc c -> t.getMem (W64 a)=s.getMem (W64 a)) /\
     SameF 48 s t ((s54T nds).eb c) es.length:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hSP:S54_SP_F=0xfffca0:=rfl
 have hs:∀ i,Tab.sa i=0x110000+32*i:=fun _ => rfl
 have hst2:st % 2 < 2:=Nat.mod_lt _ (by om)
 have hcN:(s54T nds).Nd c:=⟨by om,by change c < 2*412;omega⟩
 have hdN:(s54T nds).Nd d:=⟨by om,by change d < 2*412;omega⟩
 have hcd:c ≠ d:=by om
 have hxor:c ^^^ 1=d:=by
  have a1:(c ^^^ 1) / 2=c / 2:=by rw [Nat.xor_div_two];simp
  have a2:(c ^^^ 1) % 2=(c+1) % 2:=Nat.xor_mod_two_eq
  om
 have hlg:d.log2=c.log2:=by rw [hc,hd,log2_kid54 h1 hst2,log2_kid54 h1 (Nat.mod_lt _ (by om))]
 have hlgp:c.log2=p.log2+1:=by rw [hc,log2_kid54 h1 hst2]
 have cp:c / 2=p:=by om
 obtain ⟨rP,lg1,lg10,-,-⟩:=s54_nodeRow (i:=c) ⟨by om,by omega⟩
 obtain ⟨eb1,e8,e0,eB⟩:=s54_eb_ok nds hcN
 obtain ⟨ebD1,eD8,eD0,eDB⟩:=s54_eb_ok nds hdN
 obtain ⟨lb1,l8,lL,lH⟩:=s54_lb_ok nds hcN
 obtain ⟨lbD1,lD8,lDL,lDH⟩:=s54_lb_ok nds hdN
 obtain ⟨m1,mA,mX,m20,mW⟩:=s54_mod_ok nds hcN
 obtain ⟨rc1,rc2,-,rc4⟩:=s54_room_le nds hcN
 obtain ⟨rd1,rd2,-,rd4⟩:=s54_room_le nds hdN
 have btc:(s54T nds).bt c=s54Mod c:=rfl
 have btd:s54Mod d=s54Mod c:=by rw [← hxor];exact mX
 have shd:s54Sh d=s54Sh c:=by unfold s54Sh;rw [hlg]
 set m:=s54Mod c with hm
 obtain ⟨r8,r9⟩:=hA
 have rowc:(s54T nds).row c=(s54T nds).row p+64:=by unfold Tab.row;rw [hlgp];ring
 have rB:=rowB nds (i:=c) (by om) (by om)
 have rowv:(s54T nds).row c=0xfffd30+64*c.log2:=rfl
 have W:∀ k < 8,k ≠ 6 -> s.getMem (s.getReg .x9+W64 (8*k))=(s54T nds).w c.log2 k:=fun k hk h6 => by
  rw [r9,ad8];exact lz_rowT hE (by om) (by om) hk h6
 have W0:s.getMem (s.getReg .x9)=(s54T nds).w c.log2 0:=by
  have:=W 0 (by om) (by om);rwa [show (W64 (8*0):Word)=0#64 from rfl,BVZ] at this
 have Wk:∀ k < 8,k ≠ 6 -> ∀ q:Word,q=W64 (8*k) -> s.getMem (s.getReg .x9+q)=(s54T nds).w c.log2 k :=
  fun k hk h6 q hq => hq ▸ W k hk h6
 set v:=(es.getD j default).v with hv
 obtain ⟨⟨V0,V1,V2⟩,-,-,-⟩:=hN.ents j hj
 have hx:v.toNat % m < m:=Nat.mod_lt _ (by om)
 set x:=v.toNat % m with hxd
 obtain ⟨BW,BC⟩:=hN.bk x hx
 obtain ⟨DW,DC⟩:=hD.bk x (by rw [show (s54T nds).bt d=s54Mod d from rfl,btd];exact hx)
 set l:=inResidue m es (List.range j) x with hl
 set ps:=inResidue m es' (List.range rd) x with hps
 replace BW:s.getMem (W64 ((s54T nds).lb c+8*x))=W64 (hd1 l+2 ^ 32*hd1 l.reverse):=BW
 replace BC:Chain 32 s ((s54T nds).eb c) l:=BC
 rw [show (s54T nds).bt d=m from btd,← hps] at DW DC
 have lL:∀ k ∈ l,k < j:=fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
 have psL:∀ k ∈ ps,k < rd:=fun k hk => List.mem_range.mp (List.mem_filter.mp hk).1
 have hNl:=hN.le
 have hNr:=hN.room
 have hDr:=hD.room
 have hDl:=hD.le
 have dl1:=lz_hd1_le (n:=j) lL
 have dl2:=lz_hd1_le (l:=l.reverse) (n:=j) (fun k hk => lL k (List.mem_reverse.mp hk))
 have dp1:=lz_hd1_le (n:=rd) psL
 have dp2:=lz_hd1_le (l:=ps.reverse) (n:=rd) (fun k hk => psL k (List.mem_reverse.mp hk))
 have sepE:=lz_sep_rng (nds:=nds) (i:=c) (j:=d) ⟨by om,by omega⟩ ⟨by om,by omega⟩ hcd
  (x:=(s54T nds).eb c) (y:=(s54T nds).eb c+24*(s54T nds).room c) (x':=(s54T nds).eb d) (y':=(s54T nds).eb d+24*(s54T nds).room d)
  (fun a a1 a2 => Or.inr ⟨hcN,Or.inl ⟨a1,a2⟩⟩) (fun a a1 a2 => Or.inr ⟨hdN,Or.inl ⟨a1,a2⟩⟩) (by om) (by om)
 have sepL:=lz_sep_rng (nds:=nds) (i:=c) (j:=d) ⟨by om,by omega⟩ ⟨by om,by omega⟩ hcd
  (x:=(s54T nds).lb c) (y:=(s54T nds).lb c+8*s54Alloc c) (x':=(s54T nds).lb d) (y':=(s54T nds).lb d+8*s54Alloc d)
  (fun a a1 a2 => Or.inr ⟨hcN,Or.inr (Or.inl ⟨a1,a2⟩)⟩) (fun a a1 a2 => Or.inr ⟨hdN,Or.inr (Or.inl ⟨a1,a2⟩)⟩)
  (by have:=Nat.two_pow_pos (s54Sh c - 3);unfold s54Alloc;om) (by have:=Nat.two_pow_pos (s54Sh d - 3);unfold s54Alloc;om)
 have aD:s54Alloc d=s54Alloc c:=by unfold s54Alloc;rw [shd]
 rw [aD] at sepL lDH
 have hmk:c < 206 -> s.getMem (s.getReg .x9+24#64)=W64 (m+(if c < 206 then 2 ^ 64 % m else 0)*2 ^ 32) /\
     (if c < 206 then 2 ^ 64 % m else 0)=2 ^ 64 % m:=by
  intro hlt
  have hm':m=mMod 3 c.log2:=by rw [hm];unfold s54Mod;rw [if_pos hlt]
  have h64:=pow64_mod c.log2 (by have:=(Nat.log2_lt (by om)).mpr (show c < 2 ^ 8 by om);om)
  rw [← hm'] at h64
  refine ⟨?_,by rw [if_pos hlt]⟩
  rw [Wk 3 (by om) (by om) _ rfl,mW hlt,if_pos hlt,h64]
  split_ifs <;> rfl
 have R:=s54_ms_read_safe s hpc c j ((s54T nds).eb c) ((s54T nds).lb c) ((s54T nds).lb d) m
  (if c < 206 then 2 ^ 64 % m else 0) (s54Sh c) st n (hd1 ps) v (by om) (by om) (by om) m1 m20
  (by split_ifs <;> [exact Nat.mod_lt _ (by om);om]) rP.sh_hi hst64
  r8 hE.s2 hE.s6 hE.s7 r10 (by rw [hE.sp,tn (by om)];om) (by rw [hE.sp,tn (by om)];om) (by rw [hE.sp,tn (by om)];om)
  (by rw [r9,tn (by om),rowv];om) (by rw [r9,tn (by om)];om) (by rw [r9,tn (by om),rowv];om)
  (fun idx hidx => by
   rw [r9,hE.sp,ad8,ad8,ad8]
   exact ⟨ne' (by om) (by om) (by om),ne' (by om) (by om) (by om)⟩)
  (by rw [Wk 1 (by om) (by om) _ rfl,W0];exact eb1)
  hmk
  (fun hge => by rw [hm];unfold s54Mod;rw [if_neg (by om)])
  (by rw [Wk 5 (by om) (by om) _ rfl];unfold s54Sh s54N;rw [w_ne6 nds (by om),BitVec.ofNat_toNat,BitVec.setWidth_eq])
  (by rw [Wk 4 (by om) (by om) _ rfl];exact lb1)
  (by rw [Wk 4 (by om) (by om) _ rfl,hxor,← shd,← hlg];exact lbD1)
  e8 (by om) l8 (by have:=mA;om) lD8 (by have:=mA;om)
  ⟨by rw [cp];om,by rw [cp];om,by rw [cp];omega⟩
  (by rcases sepL with h | h <;> [left;right] <;> om)
  V0 V1 V2
  ⟨hd1 l,hd1 l.reverse,by om,by om,by rw [BW,Nat.mul_comm],fun _ => ⟨by om,by om,by omega⟩⟩
  ⟨hd1 ps.reverse,by om,by om,by rw [DW,Nat.mul_comm]⟩
  (by rw [cp];exact hn) (by rw [cp];exact hst)
 dsimp only at R
 obtain ⟨t,kst,cyc,hk75,-,run,pc,t8,t9,t24,t25,mP8,mP16,mP24,bw,fz,regs,mo⟩:=R
 rw [hE.sp,tn (by om)] at mo
 have htl:(s.getMem (W64 ((s54T nds).lb c+8*x))).toNat / 2 ^ 32=hd1 l.reverse:=by
  rw [BW,BVN (by om)];om
 rw [htl] at bw fz mo
 have hF:(s54T nds).F=0xfffca0:=rfl
 have keepA:∀ a,a < MEMORY_BYTES -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) -> (a < Tab.sa p+8 \/ Tab.sa p+32 ≤ a) ->
     (a < (s54T nds).lb c+8*x \/ (s54T nds).lb c+8*x+8 ≤ a) ->
     (0 < hd1 l.reverse -> a < (s54T nds).eb c+24*(hd1 l.reverse - 1)+16 \/ (s54T nds).eb c+24*(hd1 l.reverse - 1)+24 ≤ a) ->
     t.getMem (W64 a)=s.getMem (W64 a):=by
  intro a ha h0 h2 h3 h4
  apply bOut mo ha
  intro r hr
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl | rfl | rfl) | hr
  · dsimp only;om
  · rw [hs,← cp] at h2;om
  · exact h3
  · split_ifs at hr with hz
    · rw [List.mem_singleton.mp hr];exact h4 hz
    · simp at hr
 have keepC:∀ a,a < MEMORY_BYTES -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) -> ¬ (S54Own (s54T nds) c a /\ ¬ (Tab.sa c ≤ a /\ a < Tab.sa c+32)) ->
     ¬ (Tab.sa p+8 ≤ a /\ a < Tab.sa p+32) -> t.getMem (W64 a)=s.getMem (W64 a):=by
  intro a ha h0 h1 h2
  refine keepA a ha h0 (by om) ?_ ?_
  · by_contra k
    exact h1 ⟨Or.inr ⟨hcN,Or.inr (Or.inl ⟨by om,by have:=mA;omega⟩)⟩,by rw [hs];omega⟩
  · intro hz;by_contra k
    exact h1 ⟨Or.inr ⟨hcN,Or.inl ⟨by om,by omega⟩⟩,by rw [hs];omega⟩
 have ownD:∀ a,S54Own (s54T nds) d a -> ¬ (Tab.sa d+8 ≤ a /\ a < Tab.sa d+32) ->
     t.getMem (W64 a)=s.getMem (W64 a):=fun a ho _ => by
  have sc:=s54Own_scr nds (by om) ho
  refine keepC a sc.2 (fun h => sc.1 (Or.inr (by rw [hF];exact h))) (fun ⟨hoc,_⟩ => hcd (s54T_sep nds c d a (by om) (by om) (by om) (by om) hoc ho)) fun k => ?_
  have:=s54T_sep nds p d a (by om) (by om) (by om) (by om) (Or.inl ⟨by om,by omega⟩) ho
  om
 have hjL:j ∉ List.range j:=by simp
 have hLL:∀ k ∈ List.range j,k < es.length:=fun k hk => by have:=List.mem_range.mp hk;om
 have LN:LnkM 32 ((s54T nds).lb c) ((s54T nds).eb c) m es.length j x l s t:=by
  rcases List.eq_nil_or_concat l with hl0 | ⟨l',z,hlz⟩
  · rw [hl0] at bw fz keepA
    have keep:∀ a,(s54T nds).eb c ≤ a -> a < S54_TAB_HI -> (a < (s54T nds).lb c+8*x \/ (s54T nds).lb c+8*x+8 ≤ a) ->
        t.getMem (W64 a)=s.getMem (W64 a):=fun a h1 h2 h3 =>
     keepA a (by om) (by om) (by rw [hs];om) h3 (by simp [hd1])
    refine ⟨?_,fun y hy hne => keep _ (by om) (by om) (by om),fun k hk => keep _ (by om) (by om) (by om),
     fun k hk => keep _ (by om) (by om) (by om),fun k hk => ?_⟩
    · rw [bw,if_pos (by rfl),hl0];congr 1;simp only [List.nil_append,hd1];ring
    · rw [hl0];simp only [List.getLast?_nil,reduceCtorEq,↓reduceIte,Nat.add_zero]
      unfold Sr.lw;rw [keep _ (by om) (by om) (by om)]
  · rw [List.concat_eq_append] at hlz
    have rz:hd1 l.reverse=z+1:=by rw [hlz,List.reverse_append];rfl
    rw [rz] at bw fz keepA
    have hz:z < j:=lL z (by rw [hlz];simp)
    rw [if_neg (by om)] at bw
    have fz:=fz (by om)
    rw [Nat.add_sub_cancel] at fz keepA
    have keep:∀ a,(s54T nds).eb c ≤ a -> a < S54_TAB_HI -> (a < (s54T nds).lb c+8*x \/ (s54T nds).lb c+8*x+8 ≤ a) ->
        (a < (s54T nds).eb c+24*z+16 \/ (s54T nds).eb c+24*z+24 ≤ a) -> t.getMem (W64 a)=s.getMem (W64 a) :=
     fun a h1 h2 h3 h4 => keepA a (by om) (by om) (by rw [hs];om) h3 (fun _ => h4)
    have hh:hd1 (l ++ [j])=hd1 l:=by rw [hlz];cases l' <;> rfl
    have z0:fld 32 s ((s54T nds).eb c) z=0:=last0 BC (by rw [hlz];simp)
    refine ⟨?_,fun y hy hne => keep _ (by om) (by om) (by om) (by om),fun k hk => keep _ (by om) (by om) (by om) (by om),
     fun k hk => keep _ (by om) (by om) (by om) (by om),fun k hk => ?_⟩
    · rw [bw,BW,BVN (by om),hh];congr 1;om
    · rw [hlz,List.getLast?_append,List.getLast?_singleton,Option.some_or]
      by_cases cz:z=k
      · subst cz
        rw [if_pos rfl];unfold Sr.lw
        rw [fz]
        exact or_fld (Or.inl rfl) (by om) z0
      · rw [if_neg (fun e => cz (Option.some.inj e)),Nat.add_zero];unfold Sr.lw
        rw [keep _ (by om) (by om) (by om) (by om)]
 have S:=LnkM.spec (L:=List.range j) (by om) LN (Or.inl rfl) hN.ents (by om) hj hLL List.nodup_range hjL (hN.nx j hj le_rfl) hN.bk
 have cntc:t.getMem (W64 (Tab.sa c))=s.getMem (W64 (Tab.sa c)) :=
  keepA _ (by rw [hs];om) (by rw [hs];om) (by rw [hs,hs];om) (by rw [hs];om) (fun _ => by rw [hs];om)
 have hND:=hD.frameW hdN ownD
 refine ⟨t,kst,cyc,hk75,run,pc,⟨⟨by rw [t8,cp],?_⟩,by rw [t24,hs,cp],t25⟩,?_,hND,?_,?_,regs,keepC,?_,?_,?_⟩
 · rw [t9,r9,rowc,← ad8];exact BitVec.add_sub_cancel _ _
 · refine ⟨cntc.trans hN.cnt,hN.room,by om,S.1,fun k hk hk' => ?_,?_⟩
   · rw [S.2.2.2 k hk (by simp;om)];exact hN.nx k hk (by om)
   · rw [List.range_succ];exact S.2.1
 · rw [hs,← cp];exact mP8
 · refine ⟨j,ps,rfl,by rw [hs,← cp];exact mP16,by rw [hs,← cp];exact mP24,?_⟩
   have hd':2*p+(st+1) % 2=d:=hd.symm
   rw [hd']
   refine DC.congr fun k hk => ?_
   have hk':k < rd:=psL k hk
   unfold fld Sr.lw
   rw [ownD _ (Or.inr ⟨hdN,Or.inl ⟨by om,by have:=hD.le;have:=hD.room;omega⟩⟩) (by rw [hs];om)]
 · intro a ha
   apply mo a
   intro r hr
   have w1:=ha (0x110000,S54_TAB_HI) (by simp)
   have w2:=ha ((s54T nds).F+112,(s54T nds).F+144) (by simp)
   dsimp only at w1 w2;rw [hF] at w2
   simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with (rfl | rfl | rfl) | hr
   · dsimp only;om
   · dsimp only;om
   · dsimp only;have:=mA;om
   · split_ifs at hr with hz
     · rw [List.mem_singleton.mp hr];dsimp only;om
     · simp at hr
 · intro a a1 a2
   have u1:=(s54_ub_ok nds hcN).2.2.2
   have u2:=(s54_lu_ok nds hcN).1 (by om)
   have u3:=(s54_eb_ok nds hcN).2.2.2
   have u4:=(s54_room_le nds hcN).1
   have u5:=hN.room
   exact keepA a (by om) (by om) (by rw [hs];om) (by om) (fun hz => by
    om)
 · exact fun k hk => S.2.2.1 48 (Or.inr rfl) (by dc) k hk
shrincs_block jB0:=rawRun {} ((CODE_ms_search.drop 100).take 3) 0x1000#64 3
shrincs_block jB4:=rawRun {} ((CODE_ms_search.drop 104).take 1) 0x1000#64 1
shrincs_block jB5:=rawRun {} ((CODE_ms_search.drop 105).take 2) 0x1000#64 2
shrincs_block jB7:=rawRun {} ((CODE_ms_search.drop 107).take 7) 0x1000#64 7
shrincs_block jB14:=rawRun {} ((CODE_ms_search.drop 114).take 3) 0x1000#64 3
shrincs_block jB17:=rawRun {} ((CODE_ms_search.drop 117).take 1) 0x1000#64 1
shrincs_block jB18:=rawRun {} ((CODE_ms_search.drop 118).take 1) 0x1000#64 1
shrincs_block jB19:=rawRun {} ((CODE_ms_search.drop 119).take 3) 0x1000#64 3
shrincs_block jB22:=rawRun {} ((CODE_ms_search.drop 122).take 3) 0x1000#64 3
shrincs_block jB26:=rawRun {} ((CODE_ms_search.drop 126).take 1) 0x1000#64 1
shrincs_block jB30:=rawRun {} ((CODE_ms_search.drop 130).take 1) 0x1000#64 1
theorem jm_b0 (s:MachineState) (hpc:s.pc=ad MB 100) {A:Nat}
    (e5:s.getReg .x22+s.getReg .x8 <<< ((5#64:Word).toNat % 64)=W64 A)
    (ok:safeAccessValid (W64 A) 8=true) :
    ∃ t,LzBlk 3 103 [.x5,.x24,.x25] s t /\ t.getReg .x24=W64 A /\
     t.getReg .x25=s.getMem (W64 A):=by
 refine ⟨_,⟨symRun_safe_reloc jB0 rfl (CodeAt.sub codeAt_ms_search 100 3 (by dc)) s hpc (by
  simp only [Result.obligsSafe,jB0.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,e5,BVZ]
  exact ok),?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_,?_⟩
 · rw [SPC];dsimp only [jB0.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,jB0.res,RegFile.get,E.eval,BinOp.eval,e5]
 · simp only [SGR,jB0.res,RegFile.get,E.eval,BinOp.eval,e5,BVZ]
theorem jm_b4 (s:MachineState) (hpc:s.pc=ad MB 104) :
    ∃ t,LzBlk 1 (if ¬ (s.getReg .x25).toNat < (s.getReg .x5).toNat then 131 else 105) [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc jB4 rfl (CodeAt.sub codeAt_ms_search 104 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [jB4.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
theorem jm_b5 (s:MachineState) (hpc:s.pc=ad MB 105) (hv:safeAccessValid (s.getReg .x24+24#64) 8=true) :
    ∃ t,LzBlk 2 (if s.getMem (s.getReg .x24+24#64)=0#64 then 107 else 127) [.x7] s t:=by
 refine ⟨_,⟨symRun_safe_reloc jB5 rfl (CodeAt.sub codeAt_ms_search 105 2 (by dc)) s hpc (by
  simp only [Result.obligsSafe,jB5.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [jB5.res,E.eval,BinOp.eval,CmpOp.eval];exact pcF (cN _ _) rfl rfl
theorem jm_b7 (s:MachineState) (hpc:s.pc=ad MB 107) {B:Nat}
    (e6:s.getReg .x22+s.getReg .x8 <<< ((6#64:Word).toNat % 64)=W64 B)
    (o8:safeAccessValid (s.getReg .x24+8#64) 8=true)
    (oB8:safeAccessValid (W64 B+8#64) 8=true) (oB40:safeAccessValid (W64 B+40#64) 8=true) :
    ∃ t,LzBlk 7 (if ¬ (s.getMem (s.getReg .x24+8#64)).toNat <
        (s.getMem (W64 B+8#64)+s.getMem (W64 B+40#64)).toNat then 131 else 114)
     [.x5,.x6,.x7,.x28,.x29] s t /\
     t.getReg .x5=s.getMem (s.getReg .x24+8#64) /\ t.getReg .x7=s.getMem (W64 B+8#64) /\
     t.getReg .x28=s.getMem (W64 B+40#64):=by
 refine ⟨_,⟨symRun_safe_reloc jB7 rfl (CodeAt.sub codeAt_ms_search 107 7 (by dc)) s hpc (by
  simp only [Result.obligsSafe,jB7.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,e6]
  exact ⟨oB40,oB8,o8⟩),?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_,?_,?_⟩
 · rw [SPC];dsimp only [jB7.res,E.eval,BinOp.eval,CmpOp.eval];simp only [e6];exact pcT (cV _ _) rfl rfl
 · simp only [SGR,jB7.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGR,jB7.res,RegFile.get,E.eval,BinOp.eval,e6]
 · simp only [SGR,jB7.res,RegFile.get,E.eval,BinOp.eval,e6]
theorem jm_b14 (s:MachineState) (hpc:s.pc=ad MB 114) :
    ∃ t,LzBlk 3 (if s.getReg .x5 &&& 1#64=0#64 then 118 else 117) [.x6,.x10] s t /\
     t.getReg .x10=s.getReg .x5 >>> ((1#64:Word).toNat % 64) /\ t.getReg .x6=s.getReg .x5 &&& 1#64:=by
 refine ⟨_,⟨symRun_safe_reloc jB14 rfl (CodeAt.sub codeAt_ms_search 114 3 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_,?_⟩
 · rw [SPC];dsimp only [jB14.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
 · simp only [SGR,jB14.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGR,jB14.res,RegFile.get,E.eval,BinOp.eval]
theorem jm_b17 (s:MachineState) (hpc:s.pc=ad MB 117) :
    ∃ t,LzBlk 1 118 [.x7] s t /\ t.getReg .x7=s.getReg .x28:=by
 refine ⟨_,⟨symRun_safe_reloc jB17 rfl (CodeAt.sub codeAt_ms_search 117 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [jB17.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,jB17.res,RegFile.get,E.eval,BinOp.eval,BVZ]
theorem jm_b18 (s:MachineState) (hpc:s.pc=ad MB 118) :
    ∃ t,LzBlk 1 (if (s.getReg .x10).toNat < (s.getReg .x7).toNat then 122 else 119) [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc jB18 rfl (CodeAt.sub codeAt_ms_search 118 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [jB18.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cU _ _) rfl rfl
theorem jm_b19 (s:MachineState) (hpc:s.pc=ad MB 119) (hv:safeAccessValid (s.getReg .x24+8#64) 8=true) :
    ∃ t,SafeSteps s54KgImage s 3 3 t /\ t.pc=ad MB 100 /\ RegsPreserved [.x5] s t /\
     ∀ a,t.getMem a=if a=s.getReg .x24+8#64 then s.getReg .x5+1#64 else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc jB19 rfl (CodeAt.sub codeAt_ms_search 119 3 (by dc)) s hpc ?_,?_,
  SymState.regsPreserved rfl s _,fun a => ?_⟩
 · simp only [Result.obligsSafe,jB19.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv
 · rw [SPC];dsimp only [jB19.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGM,jB19.res,memEval,Addr.eval,E.eval,BinOp.eval]
   by_cases h:a=s.getReg .x24+8#64 <;> simp [h]
theorem jm_b22 (s:MachineState) (hpc:s.pc=ad MB 122) :
    ∃ t,LzBlk 3 125 [.x8,.x9] s t /\ t.getReg .x8=s.getReg .x8 <<< ((1#64:Word).toNat % 64)+s.getReg .x6 /\
     t.getReg .x9=s.getReg .x9+64#64:=by
 refine ⟨_,⟨symRun_safe_reloc jB22 rfl (CodeAt.sub codeAt_ms_search 122 3 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_,?_⟩
 · rw [SPC];dsimp only [jB22.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,jB22.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGR,jB22.res,RegFile.get,E.eval,BinOp.eval]
theorem jm_b26 (s:MachineState) (hpc:s.pc=ad MB 126):∃ t,LzBlk 1 100 [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc jB26 rfl (CodeAt.sub codeAt_ms_search 126 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [jB26.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
theorem jm_b30 (s:MachineState) (hpc:s.pc=ad MB 130):∃ t,LzBlk 1 100 [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc jB30 rfl (CodeAt.sub codeAt_ms_search 130 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [jB30.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
theorem jm_pload {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 127) (hE:SEnv nds s)
    {i st n:Nat} {p:Nat × Nat} {q:List (Nat × Nat)} (h1:1 ≤ i) (h2:i < 412) (hA:AtS (s54T nds) s i n)
    (hst:s.getMem (W64 (Tab.sa i+8))=W64 st) (hst64:st < 2 ^ 64)
    (hW:WaitAt (s54T nds) s i st (p :: q)) (hp1:p.1 < 2 ^ 16) (hp2:p.2 < 2 ^ 16) :
    ∃ t k,k ≤ 13 /\ SafeSteps s54KgImage s k k t /\ t.pc=ad MB 128 /\
     t.getReg .x10=W64 p.1 /\ t.getReg .x11=W64 p.2 /\
     RegsPreserved [.x1,.x5,.x6,.x10,.x11] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hs:Tab.sa i=0x110000+32*i:=rfl
 obtain ⟨e,j,ps,hp,hq,w16,w24,-,-⟩:=hW.cons
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall (k:=127) (w:=0x718000ef#32) (off:=1816#21) (tgt:=S54_PC_ms_pair)
  (by dc) (by dc) rfl (by dc) s hpc
 have x24:s1.getReg .x24=W64 (Tab.sa i):=(rg1 _ (by dc)).trans hA.2.1
 have ok:∀ k,k < 32 -> k % 8=0 -> safeAccessValid (s1.getReg .x24+W64 k) 8=true:=fun k hk h8 => by
  rw [x24,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];om)
 obtain ⟨s2,k2,hk2,run2,pc2,⟨v10,v11⟩,rg2,m2⟩:=s54_ms_pair_safe s1 pc1 (ok 8 (by om) rfl) (ok 16 (by om) rfl) (ok 24 (by om) rfl)
 rw [ra1] at pc2
 obtain ⟨s3,⟨run3,pc3,rg3,m3⟩⟩:∃ t,LzBlk 0 128 [] s2 t:=⟨s2,⟨SafeSteps.refl _,pc2,fun _ _ => rfl,fun _ => rfl⟩⟩
 have x8:s2.getReg .x8=W64 i:=(rg2 _ (by dc)).trans ((rg1 _ (by dc)).trans hA.1.1)
 have g8:s1.getMem (s1.getReg .x24+8#64)=W64 st:=by rw [x24,ad8,m1];exact hst
 have g16:s1.getMem (s1.getReg .x24+16#64)=W64 e:=by rw [x24,ad8,m1];exact w16
 have g24:s1.getMem (s1.getReg .x24+24#64)=W64 (j+1):=by rw [x24,ad8,m1];exact w24
 rw [g8,g16,g24] at v10 v11
 have hj:j < 2 ^ 16:=by split_ifs at hp <;> (rw [hp] at hp1 hp2;dsimp only at hp1 hp2;om)
 rw [lz_dec_val (by om)] at v10 v11
 refine ⟨s3,1+k2+0,by om,(run1.trans run2).trans run3,pc3,?_,?_,
  (rg1.trans rg2 (by dc) (by dc)).trans rg3 (fun _ h => h) (by dc),fun a => (m3 a).trans ((m2 a).trans (m1 a))⟩
 · rw [rg3 _ (by dc),v10]
   by_cases c:st % 2=1
   · rw [if_pos c] at hp;rw [hp,if_pos (fun h => by have:=(and1_iff st hst64).mp h;om)]
   · rw [if_neg c] at hp;rw [hp,if_neg (fun h => h ((and1_iff st hst64).mpr (by om)))]
 · rw [rg3 _ (by dc),v11]
   by_cases c:st % 2=1
   · rw [if_pos c] at hp;rw [hp,if_pos (fun h => by have:=(and1_iff st hst64).mp h;om)]
   · rw [if_neg c] at hp;rw [hp,if_neg (fun h => h ((and1_iff st hst64).mpr (by om)))]
theorem jm_pairH {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {s:MachineState} (hpc:s.pc=ad MB 127)
    (hE:SEnv nds s) {i st n k x:Nat} {p:Nat × Nat} {q:List (Nat × Nat)} {l r:PSt} (h1:2 ≤ i) (h2:i < 412)
    (hA:AtS (s54T nds) s i n) (hq:IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2)
    (hst:s.getMem (W64 (Tab.sa i+8))=W64 st) (hst64:st < 2 ^ 64)
    (hW:WaitAt (s54T nds) s i st (p :: q))
    (hl:EntsAt s ((s54T nds).eb (2*i)) l.es) (hr:EntsAt s ((s54T nds).eb (2*i+1)) r.es)
    (ll:l.es.length ≤ (s54T nds).room (2*i)) (lr:r.es.length ≤ (s54T nds).room (2*i+1))
    (p1:p.1 < l.es.length) (p2:p.2 < r.es.length) :
    AmtS s (askP c k x l r p) 80 fun t e _ m => m=1 /\ t.pc=ad MB 129 /\ SEnv nds t /\ AtS (s54T nds) t i n /\
     Z.ERegs t e /\ e.li=p.1 /\ e.ri=p.2 /\ WaitAt (s54T nds) t i st q /\
     LzSame nds (fun a => Tab.sa i+24 ≤ a /\ a < Tab.sa i+32) s t /\ LzKeep nds s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hSP:S54_SP_F=0xfffca0:=rfl
 have hs:Tab.sa i=0x110000+32*i:=rfl
 have hF:(s54T nds).F=0xfffca0:=rfl
 have nl:(s54T nds).Nd (2*i):=⟨by om,by change 2*i < 2*412;omega⟩
 have nr:(s54T nds).Nd (2*i+1):=⟨by om,by change 2*i+1 < 2*412;omega⟩
 obtain ⟨ebl1,el8,el0,elB⟩:=s54_eb_ok nds nl
 obtain ⟨ebr1,er8,er0,erB⟩:=s54_eb_ok nds nr
 have lg:=log2_kid54 (i:=i) (e:=0) (by om) (by om)
 have lg':=log2_kid54 (i:=i) (e:=1) (by om) (by om)
 rw [Nat.add_zero] at lg
 have rml:=(s54_room_le nds nl).1
 have rmr:=(s54_room_le nds nr).1
 have lgi:i.log2 < 9:=by
  have:=(Nat.log2_lt (by om)).mpr (show i < 2 ^ 9 by om);om
 rw [lg,w_ne6 nds (by om),w_ne6 nds (by om)] at ebl1
 rw [lg',w_ne6 nds (by om),w_ne6 nds (by om)] at ebr1
 obtain ⟨s1,k1,hk1,run1,pc1,x10,x11,rg1,m1⟩:=jm_pload hpc hE (by om) h2 hA hst hst64 hW (by om) (by om)
 obtain ⟨s2,run2,pc2,ra2,rg2,m2⟩:=bcall (k:=128) (w:=0x73c000ef#32) (off:=1852#21) (tgt:=S54_PC_ms_next_pair)
  (by dc) (by dc) rfl (by dc) s1 pc1
 have rk:∀ r,r ∉ [Reg.x1,.x5,.x6,.x10,.x11] -> s2.getReg r=s.getReg r:=fun r hr =>
  (rg2 r (fun h => hr (by simp only [List.mem_singleton] at h;subst h;dc))).trans (rg1 r hr)
 have M2:∀ a,s2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 obtain ⟨kind,layer,w,i1,i2,stp,hhd,hw1,hqq⟩:=hq
 have w0:W64 w=0#64:=hw1.symm.trans rfl
 have x8:s2.getReg .x8=W64 i:=(rk _ (by dc)).trans hA.1.1
 have x9:s2.getReg .x9=W64 ((s54T nds).row i):=(rk _ (by dc)).trans hA.1.2
 have x24:s2.getReg .x24=W64 (Tab.sa i):=(rk _ (by dc)).trans hA.2.1
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 have rowk:(s54T nds).row (2*i)=(s54T nds).row i+64:=by
  show 0xfffd30+64*(2*i).log2=_;rw [lg,rowv];ring
 have Wk:∀ j,j < 8 -> s2.getMem (s2.getReg .x9+W64 (64+8*j))=s54W (i.log2+1) j:=fun j hj => by
  rw [x9,ad8,M2,← Nat.add_assoc,← rowk,rowW54 hE (by om) (by om) hj,lg]
 have W0:=Wk 0 (by om)
 have W1:=Wk 1 (by om)
 have W6:s2.getMem (s2.getReg .x9+48#64)=s54W i.log2 6:=by
  rw [x9,show (48#64:Word)=W64 (8*6) from rfl,ad8,M2,rowW54 hE (by om) (by om) (by om)]
 simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at W0 W1
 obtain ⟨⟨L0,L1,LH⟩,-⟩:=hl p.1 p1
 obtain ⟨⟨R0,R1,RH⟩,-⟩:=hr p.2 p2
 have hebL:((s2.getReg .x8 <<< 1)*s2.getMem (s2.getReg .x9+72#64)+s2.getMem (s2.getReg .x9+64#64)) +
     W64 p.1*24#64=W64 ((s54T nds).eb (2*i)+24*p.1):=by
  rw [x8,lz_shl1 i (by om),W0,W1,BitVec.mul_comm,ebl1,← ad8,BitVec.mul_comm,← BitVec.ofNat_mul]
 have hebR:((s2.getReg .x8 <<< 1)*s2.getMem (s2.getReg .x9+72#64)+s2.getMem (s2.getReg .x9+64#64)) +
     W64 p.2*24#64+s2.getMem (s2.getReg .x9+72#64)=W64 ((s54T nds).eb (2*i+1)+24*p.2):=by
  rw [x8,lz_shl1 i (by om),W0,W1,← ad8,← ebr1,← ad8 (2*i) 1,BitVec.mul_add,BitVec.mul_one,
   show W64 (24*p.2)=W64 p.2*24#64 by rw [Nat.mul_comm,BitVec.ofNat_mul]]
  ac_rfl
 have hsp:=hE.sp
 rw [← rk _ (by dc)] at hsp
 have okh:∀ j,j < 10 -> safeAccessValid (s2.getReg .x9+W64 (8*j)) 8=true:=fun j hj => by
  rw [x9,ad8,rowv];exact ok_hi (by om) (by om) (by om)
 have H:=s54_ms_next_pair_safe s2 pc2 kind layer i1 i2 stp (l.at' p.1) (r.at' p.2) p.1 p.2
  ((s54T nds).eb (2*i)+24*p.1) ((s54T nds).eb (2*i+1)+24*p.2)
  ((rk _ (by dc)).trans hE.gp) ((rk _ (by dc)).trans hE.s2) ((M2 _).trans hE.z8) ((M2 _).trans hE.z48) ((M2 _).trans hE.z56)
  LH RH ((rg2 _ (by dc)).trans x10) ((rg2 _ (by dc)).trans x11) (by om) (by om)
  (by rw [hsp,tn (by om)];om) (by rw [hsp,tn (by om)];om) (by rw [hsp,tn (by om)];om)
  (okh 6 (by om)) (okh 8 (by om)) (okh 9 (by om))
  (fun j hj => by
   rw [x9,hsp,ad8,ad8,ad8,ad8,rowv]
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
   exact ⟨ne' (by om) (by om) (by om),ne' (by om) (by om) (by om),ne' (by om) (by om) (by om)⟩)
  hebL hebR (by om) (by om) (by om) (by om)
  (by rw [x24,tn (by om),hs];om) (by rw [x24,tn (by om),hs];om) (by rw [x24,tn (by om),hs];om)
  (by rw [x9,x24,ad8,ad8,rowv,hs];exact ne' (by om) (by om) (by om))
  (by rw [x24,ad8,hs];exact ⟨ne' (by om) (by om) (by om),ne' (by om) (by om) (by om)⟩)
  (by rw [x24,ad8,hs];exact ⟨ne' (by om) (by om) (by om),ne' (by om) (by om) (by om)⟩)
  ((M2 _).trans L0) ((M2 _).trans L1) ((M2 _).trans R0) ((M2 _).trans R1)
  (by rw [x8,W6,← lz_w6 nds (by om)];exact hhd)
 dsimp only at H
 obtain ⟨e0,j0,ps,hp,hqs,w16,w24,fj,cj⟩:=hW.cons
 have g8:s2.getMem (s2.getReg .x24+8#64)=W64 st:=by rw [x24,ad8,M2];exact hst
 have hodd:((s2.getMem (s2.getReg .x24+8#64) &&& 1#64) ≠ 0#64) <-> st % 2=1:=by
  rw [g8];constructor
  · intro h;by_contra h';exact h ((and1_iff st hst64).mpr (by om))
  · intro h h';have:=(and1_iff st hst64).mp h';om
 have hnx:∀ v:Word,v=W64 ((s2.getMem (W64 ((if (s2.getMem (s2.getReg .x24+8#64) &&& 1#64) ≠ 0#64
     then (s54T nds).eb (2*i+1)+24*p.2 else (s54T nds).eb (2*i)+24*p.1)+16))).toNat / 2 ^ 32 % 2 ^ 16) ->
     v=W64 (hd1 ps):=by
  intro v hv
  rw [hv,← fj]
  by_cases cc:st % 2=1
  · rw [if_pos (hodd.mpr cc)];rw [if_pos cc] at hp;rw [hp];rw [cc];unfold fld Sr.lw;rw [M2]
  · rw [if_neg (fun h => cc (hodd.mp h))];rw [if_neg cc] at hp;rw [hp,show st % 2=0 by om]
    unfold fld Sr.lw;rw [M2];rfl
 have pl:∀ k i a,c.finish k i a=pure (merkleNodeOf a,0):=plain
 have hask:askP c k x l r p=hQuery (wireCircuit 1 le_rfl kind layer 0 i1 i2 stp [l.at' p.1,r.at' p.2]) >>=
     fun a => pure (⟨merkleNodeOf a,p.1,p.2,0⟩:PEnt):=by
  simp only [askP,pl,pure_bind,hqq,lz_wc0 w0]
 rw [hask]
 have H':=AmtS.of_run (k1:=60) (n:=1) (Q:=fun t a _ bl => bl=1 /\ t.pc=ad MB 129 /\
     t.getReg .x10=nodeLo0 (merkleNodeOf a) /\ t.getReg .x11=nodeLo1 (merkleNodeOf a) /\
     t.getReg .x12=W64 (p.1+p.2*2 ^ 16) /\
     t.getMem (W64 (Tab.sa i+24))=W64 (hd1 ps) /\
     t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
     RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29] s2 t /\
     MemEqOutside [(0xfffca0+120,0xfffca0+144),(Tab.sa i+24,Tab.sa i+32),
      (0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s2 t) H le_rfl
  (fun t a c ⟨h1,h2,h3,h4,h5,z1,z2,z3,h9,h10,_,_,hb,_⟩ _ => by
   rw [hsp,x24,tn (by om),tn (by om)] at h10
   have h5':=hnx _ h5
   rw [x24,ad8] at h5'
   exact ⟨hb,rfl,by rw [h1,ra2],h2,h3,h4,h5',z1,z2,z3,h9,h10⟩)
 refine (AmtS.steps (k1:=14) (K:=66) (run1.trans run2) (by om) (AmtS.bind H' (by om) ?_)).mono (by om)
  fun _ _ _ _ _ h => h
 rintro s3 a k3 n3 hk3 ⟨hb3,pc3,v10,v11,v12,v24,z1,z2,z3,g3,o3⟩
 obtain ⟨s4,⟨run4,pc4,rg4,m4⟩⟩:∃ t,LzBlk 0 129 [] s3 t:=⟨s3,⟨SafeSteps.refl _,pc3,fun _ _ => rfl,fun _ => rfl⟩⟩
 refine (AmtS.steps (k1:=1) (K:=0) run4 (by om) (AmtS.pure ?_)).mono (by om) fun _ _ _ _ _ h => h
 have O:∀ a:Word,(a.toNat < 0xfffca0+120 \/ 0xfffca0+144 ≤ a.toNat) -> (a.toNat < Tab.sa i+24 \/ Tab.sa i+32 ≤ a.toNat) ->
     (a.toNat < 0x1000 \/ 0x1060 ≤ a.toNat) -> s4.getMem a=s.getMem a:=fun a h1 h2 h3 => by
  rw [m4,o3 a (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq];om),M2]
 have On:∀ a,a < MEMORY_BYTES -> (a < 0xfffca0+120 \/ 0xfffca0+144 ≤ a) -> (a < Tab.sa i+24 \/ Tab.sa i+32 ≤ a) ->
     (a < 0x1000 \/ 0x1060 ≤ a) -> s4.getMem (W64 a)=s.getMem (W64 a):=fun a ha h1 h2 h3 =>
  O _ (by rw [tn ha.le];exact h1) (by rw [tn ha.le];exact h2) (by rw [tn ha.le];exact h3)
 have R4:∀ r,r ∉ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29] -> s4.getReg r=s.getReg r :=
  fun r hr => by
   rw [rg4 r (by simp),g3 r (lz_nm (l':=[Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29]) (by dc) hr),
    rk r (lz_nm (l':=[Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29]) (by dc) hr)]
 refine ⟨by om,pc4,?_,?_,?_,rfl,rfl,?_,?_,?_,?_⟩
 · exact SEnv.frameN hE (fun r hr => R4 r (by revert hr r;dc))
    (fun a ha h => On a ha (by om) (by rw [hs];om) (by om)) (by rw [m4];exact z1) (by rw [m4];exact z2) (by rw [m4];exact z3)
 · exact ⟨⟨(R4 _ (by dc)).trans hA.1.1,(R4 _ (by dc)).trans hA.1.2⟩,(R4 _ (by dc)).trans hA.2.1,(R4 _ (by dc)).trans hA.2.2⟩
 · refine ⟨(rg4 _ (by dc)).trans v10,(rg4 _ (by dc)).trans v11,merkle_hiBit_zero (inMerkle_merkleNodeOf a),?_,
    by dsimp only;om,by dsimp only;omega⟩
   rw [rg4 _ (by dc),v12,Nat.mul_comm]
 · refine ⟨e0,ps,hqs,(On _ (by rw [hs];om) (by om) (by om) (by om)).trans w16,by rw [m4];exact v24,?_⟩
   refine cj.congr fun k hk => ?_
   have:=chain_lt16 (by have:fld 32 s ((s54T nds).eb (2*i+st % 2)) j0 < 2 ^ 16:=Nat.mod_lt _ (by dc);rw [fj] at this;om) cj k hk
   have e2:(s54T nds).eb (2*i+st % 2) ≥ 0x190000 /\ (s54T nds).eb (2*i+st % 2)+24*2 ^ 16 ≤ S54_TAB_HI:=by
    rcases Nat.mod_two_eq_zero_or_one st with h | h <;> simp only [h,Nat.add_zero] <;> constructor <;> om
   unfold fld Sr.lw
   rw [On _ (by om) (by om) (by rw [hs];om) (by om)]
 · intro a ha h0 hnz hA'
   unfold Scr at h0;rw [hF] at h0
   exact On a ha (by om) (by om) (by om)
 · exact fun r hr => R4 r fun h => hr ((by decide:∀ x ∈ [Reg.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x28,.x29],x ∈ allClob) r h)
 · intro a ha
   have a0:=ha (0x1000,0x1060) (by simp)
   have a1:=ha (0x110000,S54_TAB_HI) (by simp)
   have a2:=ha ((s54T nds).F+112,(s54T nds).F+144) (by simp)
   dsimp only at a0 a1 a2;rw [hF] at a2
   exact O a (by om) (by rw [hs];om) (by om)
theorem jm_capv (nds:List (List Node)) {i:Nat} (h2:1 ≤ i) (hi:i < 412) :
    (if i < 206 then s54W i.log2 2 else 13#64).toNat=(s54T nds).cap i:=by
 show _=s54Cap i
 unfold s54Cap
 by_cases c:i < 206
 · rw [if_pos c,if_neg (by om)];rfl
 · rw [if_neg c]
   by_cases c':i < 256
   · rw [if_pos ⟨by om,c'⟩];rfl
   · rw [if_neg (by om)]
     have:i.log2=8:=(Nat.log2_eq_iff (by om)).2 ⟨by om,by omega⟩
     rw [this,lz_s54N82];rfl
theorem jm_capB {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 103) (hE:SEnv nds s) {i n:Nat}
    (h2:1 ≤ i) (hi:i < 412) (hA:AtS (s54T nds) s i n) (hn:n < 2 ^ 64) :
    ∃ t k,k ≤ 6 /\ SafeSteps s54KgImage s k k t /\ t.pc=ad MB (if (s54T nds).cap i ≤ n then 131 else 105) /\
     SEnv nds t /\ AtS (s54T nds) t i n /\ RegsPreserved [.x1,.x5] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall (k:=103) (w:=0x3fc000ef#32) (off:=1020#21) (tgt:=S54_PC_ms_fix_cap)
  (by dc) (by dc) rfl (by dc) s hpc
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 have lgi:i.log2 < 9:=by
  have:=(Nat.log2_lt (by om)).mpr (show i < 2 ^ 9 by om);om
 have x9:s1.getReg .x9=W64 ((s54T nds).row i):=(rg1 _ (by dc)).trans hA.1.2
 obtain ⟨s2,k2,hk2,run2,pc2,x5,rg2,m2⟩:=s54_ms_fix_cap_safe s1 pc1 i (by om) ((rg1 _ (by dc)).trans hA.1.1)
  ((rg1 _ (by dc)).trans hE.s7) (fun _ => by rw [x9,ad8,rowv];exact ok_hi (by om) (by om) (by om))
 rw [ra1] at pc2
 obtain ⟨s3,⟨run3,pc3,rg3,m3⟩⟩:=jm_b4 s2 pc2
 have w2:s1.getMem (s1.getReg .x9+16#64)=s54W i.log2 2:=by
  rw [x9,show (16#64:Word)=W64 (8*2) from rfl,ad8,m1,rowW54 hE (by om) (by om) (by om)]
 rw [w2] at x5
 have e:(if ¬ (s2.getReg .x25).toNat < (s2.getReg .x5).toNat then 131 else 105)=(if (s54T nds).cap i ≤ n then 131 else 105):=by
  rw [x5,jm_capv nds h2 hi,rg2 _ (by dc),rg1 _ (by dc),hA.2.2,BVN hn]
  by_cases c:(s54T nds).cap i ≤ n
  · rw [if_pos (by om),if_pos c]
  · rw [if_neg (by om),if_neg c]
 rw [e] at pc3
 have rg:RegsPreserved [.x1,.x5] s s3:=(rg1.trans rg2 (by dc) (by dc)).trans rg3 (fun _ h => h) (by dc)
 have mm:∀ a,s3.getMem a=s.getMem a:=fun a => (m3 a).trans ((m2 a).trans (m1 a))
 exact ⟨s3,1+k2+1,by om,(run1.trans run2).trans run3,pc3,hE.keepC rg (by dc) mm,
  ⟨⟨(rg _ (by dc)).trans hA.1.1,(rg _ (by dc)).trans hA.1.2⟩,(rg _ (by dc)).trans hA.2.1,(rg _ (by dc)).trans hA.2.2⟩,
  rg,mm⟩
theorem jm_btc (nds:List (List Node)) {p r:Nat} (h1:1 ≤ p) (h2:p < 412) (hr:r < 2) :
    (s54T nds).bt (2*p+r)=(s54T nds).bt (2*p):=by
 rcases (show r=0 \/ r=1 by om) with rfl | rfl
 · rfl
 · have hx:(2*p) ^^^ 1=2*p+1:=by
    have a1:(2*p ^^^ 1) / 2=(2*p) / 2:=by rw [Nat.xor_div_two];simp
    have a2:(2*p ^^^ 1) % 2=(2*p+1) % 2:=Nat.xor_mod_two_eq
    om
   have:=(s54_mod_ok nds (i:=2*p) ⟨by om,by change _ < 2*412;omega⟩).2.2.1
   rw [hx] at this;exact this
theorem jm_getD_take {es:List PEnt} {n j:Nat} (h:j < n):(es.take n).getD j default=es.getD j default:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_take,if_pos h]
theorem jm_inRes_take {β n m x:Nat} {es:List PEnt} (h:m ≤ n) :
    inResidue β (es.take n) (List.range m) x=inResidue β es (List.range m) x :=
 List.filter_congr fun j hj => by rw [jm_getD_take (by have:=List.mem_range.mp hj;om)]
theorem jm_newP_read {β nl nr st:Nat} {X Y:List PEnt} (hl:nl ≤ X.length) (hr:nr ≤ Y.length)
    (h:st / 2 < if st % 2=0 then nl else nr) :
    newP β (X.take nl) (Y.take nr) st=(inResidue β (if st % 2=0 then Y else X)
     (List.range (if st % 2=0 then min (st / 2) nr else min (st / 2+1) nl))
     (((if st % 2=0 then X else Y).getD (st / 2) default).v.toNat % β)).map
      fun k => if st % 2=0 then (st / 2,k) else (k,st / 2):=by
 have a1:(X.take nl).length=nl:=by rw [List.length_take];om
 have a2:(Y.take nr).length=nr:=by rw [List.length_take];om
 by_cases c:st % 2=0
 · simp only [if_pos c] at h
   rw [newP_eq _ _ _ _ (by rw [if_pos c];om)]
   simp only [if_pos c,a2]
   rw [jm_getD_take h,jm_inRes_take (by om)]
 · simp only [if_neg c] at h
   rw [newP_eq _ _ _ _ (by rw [if_neg c];om)]
   simp only [if_neg c,a1]
   rw [jm_getD_take h,jm_inRes_take (by om)]
theorem jm_newP_skip {β nl nr st:Nat} {X Y:List PEnt} (h:¬ st / 2 < if st % 2=0 then nl else nr) :
    newP β (X.take nl) (Y.take nr) st=[]:=by
 unfold newP
 by_cases c:st % 2=0
 · simp only [if_pos c] at h ⊢
   rw [List.getElem?_eq_none (by rw [List.length_take];om)]
 · simp only [if_neg c] at h ⊢
   rw [List.getElem?_eq_none (by rw [List.length_take];om)]
theorem jm_head {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 100) (hE:SEnv nds s) {i n hd:Nat}
    (h1:1 ≤ i) (hi:i < 412) (hA:AtN (s54T nds) s i)
    (hn:s.getMem (W64 (Tab.sa i))=W64 n) (hn64:n < 2 ^ 64)
    (hh:s.getMem (W64 (Tab.sa i+24))=W64 hd) (hd64:hd < 2 ^ 64) :
    ∃ t k,k ≤ 11 /\ SafeSteps s54KgImage s k k t /\
     t.pc=ad MB (if (s54T nds).cap i ≤ n then 131 else if hd=0 then 107 else 127) /\ SEnv nds t /\
     AtS (s54T nds) t i n /\ RegsPreserved [.x1,.x5,.x7,.x24,.x25] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have e5:s.getReg .x22+s.getReg .x8 <<< ((5#64:Word).toNat % 64)=W64 (Tab.sa i):=by
  rw [hE.s6,hA.1]
  change _+W64 i <<< (5:Nat)=_
  rw [bv_shl_ofNat_eq i 5 (by dc) (by om),show (0x110000#64:Word)=W64 0x110000 from rfl,
   bv_ofNat_add];unfold Tab.sa;congr 1;om
 obtain ⟨s1,⟨run1,pc1,rg1,m1⟩,x24,x25⟩:=jm_b0 s hpc e5 (ok_lo (by unfold Tab.sa;om) (by unfold Tab.sa VM_LO;om))
 rw [hn] at x25
 have E1:=hE.keepC rg1 (by dc) m1
 have A1:AtS (s54T nds) s1 i n:=⟨⟨(rg1 _ (by dc)).trans hA.1,(rg1 _ (by dc)).trans hA.2⟩,x24,x25⟩
 obtain ⟨s2,k2,hk2,run2,pc2,E2,A2,rg2,m2⟩:=jm_capB pc1 E1 h1 hi A1 hn64
 have rg12:RegsPreserved [.x1,.x5,.x24,.x25] s s2:=rg1.trans rg2 (by dc) (by dc)
 have m12:∀ a,s2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 by_cases hc:(s54T nds).cap i ≤ n
 · rw [if_pos hc] at pc2
   exact ⟨s2,3+k2,by om,run1.trans run2,by rw [if_pos hc];exact pc2,E2,A2,
    rg12.mono (by dc),m12⟩
 · rw [if_neg hc] at pc2
   have v:safeAccessValid (s2.getReg .x24+24#64) 8=true:=by
    rw [A2.2.1,show (24#64:Word)=W64 24 from rfl,bv_ofNat_add]
    exact ok_lo (by unfold Tab.sa;om) (by unfold Tab.sa VM_LO;om)
   obtain ⟨s3,⟨run3,pc3,rg3,m3⟩⟩:=jm_b5 s2 pc2 v
   have w:s2.getMem (s2.getReg .x24+24#64)=W64 hd:=by
    rw [A2.2.1,show (24#64:Word)=W64 24 from rfl,bv_ofNat_add,m12,hh]
   have e:(if s2.getMem (s2.getReg .x24+24#64)=0#64 then 107 else 127)=(if hd=0 then 107 else 127):=by
    rw [w]
    by_cases h0:hd=0
    · rw [if_pos (by rw [h0]),if_pos h0]
    · rw [if_neg (fun h => h0 (by have:=congrArg BitVec.toNat h;rw [BVO,NML hd64] at this;simpa using this)),if_neg h0]
   rw [e] at pc3
   have rg:RegsPreserved [.x1,.x5,.x7,.x24,.x25] s s3:=rg12.trans rg3 (by dc) (by dc)
   have mm:∀ a,s3.getMem a=s.getMem a:=fun a => (m3 a).trans (m12 a)
   exact ⟨s3,3+k2+2,by om,(run1.trans run2).trans run3,by rw [if_neg hc];exact pc3,
    E2.keepC rg3 (by dc) m3,
    ⟨⟨(rg3 _ (by dc)).trans A2.1.1,(rg3 _ (by dc)).trans A2.1.2⟩,(rg3 _ (by dc)).trans A2.2.1,(rg3 _ (by dc)).trans A2.2.2⟩,
    rg,mm⟩
theorem jm_shr1 (st:Nat) (h:st < 2 ^ 64):W64 st >>> ((1#64:Word).toNat % 64)=W64 (st / 2):=by
 apply BVE
 rw [BitVec.toNat_ushiftRight,BVN h,show (1#64:Word).toNat % 64=1 from rfl,Nat.shiftRight_eq_div_pow,
  BVN (by om)]
theorem jm_mid {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 107) (hE:SEnv nds s) {i st nl nr:Nat}
    (h1:1 ≤ i) (hi:i < 412) (hA:AtN (s54T nds) s i) (r24:s.getReg .x24=W64 (Tab.sa i))
    (hst:s.getMem (W64 (Tab.sa i+8))=W64 st) (h64:st < 2 ^ 64)
    (hl:s.getMem (W64 (Tab.sa (2*i)+8))=W64 nl)
    (hr:s.getMem (W64 (Tab.sa (2*i+1)+8))=W64 nr) (hlr:nl+nr < 2 ^ 64) :
    ∃ t k,k ≤ 12 /\ SafeSteps s54KgImage s k k t /\
     t.pc=ad MB (if nl+nr ≤ st then 131 else if st / 2 < (if st % 2=0 then nl else nr) then 122 else 119) /\
     t.getReg .x5=W64 st /\ (st < nl+nr -> t.getReg .x10=W64 (st / 2) /\ t.getReg .x6=W64 (st % 2)) /\
     RegsPreserved [.x5,.x6,.x7,.x10,.x28,.x29] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have hV:VM_LO=0xf80000:=rfl
 have e6:s.getReg .x22+s.getReg .x8 <<< ((6#64:Word).toNat % 64)=W64 (Tab.sa (2*i)):=by
  rw [hE.s6,hA.1]
  change _+W64 i <<< (6:Nat)=_
  rw [bv_shl_ofNat_eq i 6 (by dc) (by om),show (0x110000#64:Word)=W64 0x110000 from rfl,
   bv_ofNat_add];rw [hs];congr 1;om
 have v8:safeAccessValid (s.getReg .x24+8#64) 8=true:=by
  rw [r24,show (8#64:Word)=W64 8 from rfl,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];om)
 have vB8:safeAccessValid (W64 (Tab.sa (2*i))+8#64) 8=true:=by
  rw [show (8#64:Word)=W64 8 from rfl,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];om)
 have vB40:safeAccessValid (W64 (Tab.sa (2*i))+40#64) 8=true:=by
  rw [show (40#64:Word)=W64 40 from rfl,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];om)
 obtain ⟨s1,⟨run1,pc1,rg1,m1⟩,x5,x7,x28⟩:=jm_b7 s hpc e6 v8 vB8 vB40
 have g8:s.getMem (s.getReg .x24+8#64)=W64 st:=by
  rw [r24,show (8#64:Word)=W64 8 from rfl,ad8,hst]
 have gl:s.getMem (W64 (Tab.sa (2*i))+8#64)=W64 nl:=by
  rw [show (8#64:Word)=W64 8 from rfl,ad8,hl]
 have gr:s.getMem (W64 (Tab.sa (2*i))+40#64)=W64 nr:=by
  rw [show (40#64:Word)=W64 40 from rfl,ad8,← hr,hs,hs];congr 2
 rw [g8] at x5
 rw [gl] at x7
 rw [gr] at x28
 rw [g8,gl,gr,ad8,BVN h64,BVN hlr] at pc1
 by_cases c1:nl+nr ≤ st
 · rw [if_pos (by om)] at pc1
   exact ⟨s1,7,le_refl _ |>.trans (by om),run1,by rw [if_pos c1];exact pc1,x5,fun h => absurd h (by om),
    rg1.mono (by dc),m1⟩
 · rw [if_neg (by om)] at pc1
   obtain ⟨s2,⟨run2,pc2,rg2,m2⟩,x10,x6⟩:=jm_b14 s1 pc1
   rw [x5,jm_shr1 st h64] at x10
   rw [x5,lz_and1 st h64] at x6
   have e2:(if W64 (st % 2)=0#64 then 118 else 117)=(if st % 2=0 then 118 else 117):=by
    rcases Nat.mod_two_eq_zero_or_one st with h | h
    · rw [h,if_pos rfl,if_pos rfl]
    · rw [h,if_neg (by dc),if_neg (by dc)]
   rw [x5,lz_and1 st h64,e2] at pc2
   have q10:(W64 (st / 2)).toNat=st / 2:=BVN (by om)
   by_cases c2:st % 2=0
   · rw [if_pos c2] at pc2
     obtain ⟨s3,⟨run3,pc3,rg3,m3⟩⟩:=jm_b18 s2 pc2
     have y10:s2.getReg .x10=W64 (st / 2):=x10
     have y7:s2.getReg .x7=W64 nl:=(rg2 _ (by dc)).trans x7
     rw [y10,y7,q10,BVN (by om)] at pc3
     refine ⟨s3,7+3+1,by om,(run1.trans run2).trans run3,?_,(rg3 _ (by dc)).trans ((rg2 _ (by dc)).trans x5),
      fun _ => ⟨(rg3 _ (by dc)).trans x10,(rg3 _ (by dc)).trans x6⟩,
      (rg1.trans rg2 (by dc) (by dc)).trans rg3 (fun _ h => h) (by dc),fun a => (m3 a).trans ((m2 a).trans (m1 a))⟩
     rw [if_neg c1,if_pos c2];exact pc3
   · rw [if_neg c2] at pc2
     obtain ⟨s3,⟨run3,pc3,rg3,m3⟩,y7⟩:=jm_b17 s2 pc2
     obtain ⟨s4,⟨run4,pc4,rg4,m4⟩⟩:=jm_b18 s3 pc3
     have y10:s3.getReg .x10=W64 (st / 2):=(rg3 _ (by dc)).trans x10
     have y7':s3.getReg .x7=W64 nr:=y7.trans ((rg2 _ (by dc)).trans x28)
     rw [y10,y7',q10,BVN (by om)] at pc4
     refine ⟨s4,7+3+1+1,by om,((run1.trans run2).trans run3).trans run4,?_,
      (rg4 _ (by dc)).trans ((rg3 _ (by dc)).trans ((rg2 _ (by dc)).trans x5)),
      fun _ => ⟨(rg4 _ (by dc)).trans y10,(rg4 _ (by dc)).trans ((rg3 _ (by dc)).trans x6)⟩,
      (((rg1.trans rg2 (by dc) (by dc)).trans rg3 (fun _ h => h) (by dc)).trans rg4 (fun _ h => h) (by dc)),
      fun a => (m4 a).trans ((m3 a).trans ((m2 a).trans (m1 a)))⟩
     rw [if_neg c1,if_neg c2];exact pc4
def JA (nds:List (List Node)) (i a:Nat):Prop :=
 S54Own (s54T nds) i a \/ S54Own (s54T nds) (2*i) a \/ S54Own (s54T nds) (2*i+1) a
structure JK (nds:List (List Node)) (i nl nr:Nat) (X Y:List PEnt) (s0 s:MachineState) (st:Nat):Prop where
 sw:∀ a,Tab.sa (2*i) ≤ a -> a < Tab.sa (2*i)+64 -> s.getMem (W64 a)=s0.getMem (W64 a)
 el:EntsAt s ((s54T nds).eb (2*i)) X
 er:EntsAt s ((s54T nds).eb (2*i+1)) Y
 kl:2 ≤ i -> S54NodeK (s54T nds) s (2*i) (min ((st+1) / 2) nl) X
 kr:2 ≤ i -> S54NodeK (s54T nds) s (2*i+1) (min (st / 2) nr) Y
 ul:SameF 48 s0 s ((s54T nds).eb (2*i)) X.length
 ur:SameF 48 s0 s ((s54T nds).eb (2*i+1)) Y.length
 bl:∀ a,(s54T nds).ub (2*i) ≤ a -> a < (s54T nds).ub (2*i)+8*s54Alloc (2*i) ->
  s.getMem (W64 a)=s0.getMem (W64 a)
 br:∀ a,(s54T nds).ub (2*i+1) ≤ a -> a < (s54T nds).ub (2*i+1)+8*s54Alloc (2*i+1) ->
  s.getMem (W64 a)=s0.getMem (W64 a)
 rl:X.length ≤ (s54T nds).room (2*i)
 rr:Y.length ≤ (s54T nds).room (2*i+1)
 c0l:s0.getMem (W64 (Tab.sa (2*i)+8))=W64 nl
 c0r:s0.getMem (W64 (Tab.sa (2*i+1)+8))=W64 nr
structure JM (nds:List (List Node)) (i rd nl nr:Nat) (X Y:List PEnt) (s0 s:MachineState) (es:List PEnt) (st:Nat)
    (q:List (Nat × Nat)):Prop where
 env:SEnv nds s
 at_:AtN (s54T nds) s i
 regs:RegsPreserved allClob s0 s
 mem:MemEqOutside (S54Wr (s54T nds)) s0 s
 same:LzSame nds (JA nds i) s0 s
 mark:MarkZ s
 node:S54NodeL (s54T nds) s i rd es
 wst:s.getMem (W64 (Tab.sa i+8))=W64 st
 wait:WaitAt (s54T nds) s i st q
 mi:MoreI ((s54T nds).cap i) nl nr es st q
 kv:JK nds i nl nr X Y s0 s st
 nlX:nl ≤ X.length
 nrY:nr ≤ Y.length
 st64:st < 2 ^ 64
theorem JK.fr {nds:List (List Node)} {i nl nr st:Nat} {X Y:List PEnt} {s0 s t:MachineState} (h1:1 ≤ i) (hi:i < 412)
    (h:JK nds i nl nr X Y s0 s st)
    (hm:∀ j,j=2*i \/ j=2*i+1 -> ∀ a,S54Own (s54T nds) j a -> t.getMem (W64 a)=s.getMem (W64 a)) :
    JK nds i nl nr X Y s0 t st:=by
 have n1:(s54T nds).Nd (2*i):=⟨by om,by change _ < 2*412;omega⟩
 have n2:(s54T nds).Nd (2*i+1):=⟨by om,by change _ < 2*412;omega⟩
 have g1:=hm _ (Or.inl rfl)
 have g2:=hm _ (Or.inr rfl)
 have hl:=h.rl
 have hr:=h.rr
 refine ⟨fun a a1 a2 => ?_,ents_own54 n1 h.rl g1 h.el,ents_own54 n2 h.rr g2 h.er,
  fun h2 => (h.kl h2).frameW n1 fun a ha _ => g1 a ha,fun h2 => (h.kr h2).frameW n2 fun a ha _ => g2 a ha,
  fun k hk => (fld_congr (fun a b1 b2 => g1 a (Or.inr ⟨n1,Or.inl ⟨b1,by omega⟩⟩)) hk).trans (h.ul k hk),
  fun k hk => (fld_congr (fun a b1 b2 => g2 a (Or.inr ⟨n2,Or.inl ⟨b1,by omega⟩⟩)) hk).trans (h.ur k hk),
  fun a a1 a2 => (g1 a (Or.inr ⟨n1,Or.inr (Or.inr ⟨a1,a2⟩)⟩)).trans (h.bl a a1 a2),
  fun a a1 a2 => (g2 a (Or.inr ⟨n2,Or.inr (Or.inr ⟨a1,a2⟩)⟩)).trans (h.br a a1 a2),h.rl,h.rr,h.c0l,h.c0r⟩
 by_cases c:a < Tab.sa (2*i)+32
 · exact (g1 a (Or.inl ⟨a1,c⟩)).trans (h.sw a a1 a2)
 · exact (g2 a (Or.inl ⟨by unfold Tab.sa at *;om,by unfold Tab.sa at *;omega⟩)).trans (h.sw a a1 a2)
theorem jm_kids_of_same {nds:List (List Node)} {i:Nat} {A:Nat -> Prop} {s t:MachineState} (h1:1 ≤ i) (hi:i < 412)
    (h:LzSame nds A s t) (hA:∀ a,A a -> S54Own (s54T nds) i a) :
    ∀ j,j=2*i \/ j=2*i+1 -> ∀ a,S54Own (s54T nds) j a -> t.getMem (W64 a)=s.getMem (W64 a) :=
 fun j hj a ho => h.own (j:=j) (by om) ho fun ha =>
  absurd (s54T_sep nds j i a (by om) (by om) (by om) (by om) ho (hA a ha)) (by om)
theorem jm_markZ {nds:List (List Node)} {A:Nat -> Prop} {s t:MachineState} (h:MarkZ s) (hs:LzSame nds A s t)
    (hA:∀ a,A a -> ∃ j,1 ≤ j /\ j < 824 /\ S54Own (s54T nds) j a):MarkZ t:=fun k hk => by
 refine (hs _ (by unfold aMK MEMORY_BYTES;om) (by unfold Scr aMK;simp only [s54T,S54_SP_F,KG_SP69];om)
  (by unfold LzNz aMK;om) fun ha => ?_).trans (h k hk)
 obtain ⟨j,j1,j2,ho⟩:=hA _ ha
 have:=(s54_own_wrk nds j2 ho).1
 unfold aMK at this;om
theorem jm_JA {nds:List (List Node)} {i a:Nat} (h1:1 ≤ i) (hi:i < 412) (h:JA nds i a) :
    ∃ j,1 ≤ j /\ j < 824 /\ S54Own (s54T nds) j a:=by
 rcases h with h | h | h
 · exact ⟨i,h1,by om,h⟩
 · exact ⟨2*i,by om,by om,h⟩
 · exact ⟨2*i+1,by om,by om,h⟩
theorem jm_memW {nds:List (List Node)} {s0 s t:MachineState} {rs:List (Nat × Nat)}
    (h:MemEqOutside (S54Wr (s54T nds)) s0 s) (h':MemEqOutside rs s t)
    (hr:∀ r ∈ rs,0x110000 ≤ r.1 /\ r.2 ≤ S54_TAB_HI):MemEqOutside (S54Wr (s54T nds)) s0 t:=fun a ha =>
 (h' a fun r hm => by
  have:=hr r hm
  have:=ha (0x110000,S54_TAB_HI) (by simp [S54Wr])
  om).trans (h a ha)
theorem JK.cl {nds:List (List Node)} {i nl nr st:Nat} {X Y:List PEnt} {s0 s:MachineState} (h:JK nds i nl nr X Y s0 s st) :
    s.getMem (W64 (Tab.sa (2*i)+8))=W64 nl:=(h.sw _ (by om) (by om)).trans h.c0l
theorem JK.cr {nds:List (List Node)} {i nl nr st:Nat} {X Y:List PEnt} {s0 s:MachineState} (h:JK nds i nl nr X Y s0 s st) :
    s.getMem (W64 (Tab.sa (2*i+1)+8))=W64 nr :=
 (h.sw _ (by unfold Tab.sa;om) (by unfold Tab.sa;om)).trans h.c0r
theorem jm_cap1 (nds:List (List Node)):(s54T nds).cap 1=0:=show s54Cap 1=0 by dc
theorem jm_wait_fr {nds:List (List Node)} {s t:MachineState} {i st:Nat} {q:List (Nat × Nat)} (h1:1 ≤ i) (hi:i < 412)
    (h:WaitAt (s54T nds) s i st q) (hq:∀ p ∈ q,p.1 < (s54T nds).room (2*i) /\ p.2 < (s54T nds).room (2*i+1))
    (hm:∀ a,(Tab.sa i+16 ≤ a /\ a < Tab.sa i+32) \/ S54Own (s54T nds) (2*i+st % 2) a ->
     t.getMem (W64 a)=s.getMem (W64 a)):WaitAt (s54T nds) t i st q:=by
 obtain ⟨e,ps,rfl,w2,w3,w4⟩:=h
 have hc:(s54T nds).Nd (2*i+st % 2):=⟨by om,by have:=Nat.mod_lt st (show 2 > 0 by om);change _ < 2*412;omega⟩
 have hps:∀ j ∈ ps,j < (s54T nds).room (2*i+st % 2):=fun j hj => by
  have:=hq _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · simp only [h0,if_neg (show ¬ (0=1) by om)] at this ⊢;simpa using this.1
  · simp only [h0,if_pos rfl] at this ⊢;simpa using this.2
 refine ⟨e,ps,rfl,(hm _ (Or.inl ⟨by om,by omega⟩)).trans w2,(hm _ (Or.inl ⟨by om,by omega⟩)).trans w3,?_⟩
 exact Chain.frameZ (n:=(s54T nds).room (2*i+st % 2))
  (fun j hj => hm _ (Or.inr (Or.inr ⟨hc,Or.inl ⟨by om,by omega⟩⟩))) ps hps w4
set_option maxHeartbeats 8000000 in
theorem jm_ask {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {i rd nl nr k x st:Nat} {l r:PSt}
    {es:List PEnt} {p:Nat × Nat} {q:List (Nat × Nat)} {s0 s:MachineState} (h1:1 ≤ i) (hi:i < 412)
    (hq:IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2)
    (h:JM nds i rd nl nr l.es r.es s0 s es st (p :: q)) (hpc:s.pc=ad MB 100) (hn:es.length < (s54T nds).cap i) :
    AmtS s (askP c k x l r p) 110 fun t e _ m => m=1 /\ t.pc=ad MB 100 /\ JM nds i rd nl nr l.es r.es s0 t (es ++ [e]) st q:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have i2:2 ≤ i:=by
  by_contra hc
  obtain rfl:i=1:=by om
  rw [jm_cap1] at hn;om
 have hNd:(s54T nds).Nd i:=⟨by om,by change i < 2*412;omega⟩
 have n1:(s54T nds).Nd (2*i):=⟨by om,by change _ < 2*412;omega⟩
 have n2:(s54T nds).Nd (2*i+1):=⟨by om,by change _ < 2*412;omega⟩
 have rmi:(s54T nds).room i=2*(s54T nds).cap i:=if_pos (show i < 412 by om)
 have cpi:=(s54_room_le nds hNd).1
 have rl:=h.kv.rl
 have rr:=h.kv.rr
 have rcl:=(s54_room_le nds n1).1
 have rcr:=(s54_room_le nds n2).1
 have nlX:=h.nlX
 have nrY:=h.nrY
 have hpr:=h.mi.rng p (List.mem_append_right _ List.mem_cons_self)
 have hqr:∀ y ∈ q,y.1 < (s54T nds).room (2*i) /\ y.2 < (s54T nds).room (2*i+1):=fun y hy => by
  have:=h.mi.rng y (List.mem_append_right _ (List.mem_cons_of_mem _ hy));om
 obtain ⟨e0,ps,hqps,w16,w24,wch⟩:=h.wait
 obtain ⟨j0,ps',rfl⟩:∃ j0 ps',ps=j0 :: ps':=by
  cases ps with
  | nil => simp at hqps
  | cons j0 ps' => exact ⟨j0,ps',rfl⟩
 have hj0:j0 < 2 ^ 16:=by
  simp only [List.map_cons,List.cons.injEq] at hqps
  obtain ⟨hp,-⟩:=hqps
  split_ifs at hp <;> (rw [hp] at hpr;dsimp only at hpr;om)
 have st64:st < 2 ^ 64:=by have:=h.st64;om
 have hlen:=h.node.room
 obtain ⟨s1,k1,hk1,run1,pc1,E1,A1,rg1,m1⟩:=jm_head hpc h.env h1 hi h.at_ h.node.cnt (by om) w24 (by simp only [hd1];om)
 rw [if_neg (by om),if_neg (by simp [hd1])] at pc1
 have P:=jm_pairH plain pc1 E1 i2 hi A1 hq ((m1 _).trans h.wst) st64 (lz_wait_same m1 h.wait)
  (ents_own54 n1 rl (fun a _ => m1 _) h.kv.el) (ents_own54 n2 rr (fun a _ => m1 _) h.kv.er) rl rr (by om) (by om)
 rw [← bind_pure (askP c k x l r p)]
 refine AmtS.steps (k1:=11) (K:=99) run1 hk1 (AmtS.bind P (by om) ?_)
 rintro t e κ m hκ ⟨rfl,pct,Et,At,Rt,eli,eri,Wt,St,Kt⟩
 obtain ⟨s2,run2,pc2,ra2,rg2,m2⟩:=bcall (k:=129) (w:=0x4f0000ef#32) (off:=1264#21) (tgt:=S54_PC_ms_append)
  (by dc) (by dc) rfl (by dc) t pct
 have E2:=Et.keepC rg2 (by dc) m2
 have A2:AtS (s54T nds) s2 i es.length :=
  ⟨⟨(rg2 _ (by dc)).trans At.1.1,(rg2 _ (by dc)).trans At.1.2⟩,(rg2 _ (by dc)).trans At.2.1,(rg2 _ (by dc)).trans At.2.2⟩
 have Nt:S54NodeL (s54T nds) t i rd es:=h.node.frameW hNd fun a ho h' =>
  (St.own (j:=i) (by om) ho fun h3 => h' ⟨by om,h3.2⟩).trans (m1 _)
 have N2:=Nt.frameZ hNd fun a _ => m2 _
 obtain ⟨r10,r11,hv,r12,l0,l1⟩:=Rt
 obtain ⟨s3,run3,pc3,A3,N3,rg3,mo3⟩:=lz_app pc2 E2 hNd A2 N2 (by om) ((rg2 _ (by dc)).trans r10)
  ((rg2 _ (by dc)).trans r11) hv ((rg2 _ (by dc)).trans r12) l0 l1
 rw [ra2] at pc3
 obtain ⟨s4,⟨run4,pc4,rg4,m4⟩⟩:=jm_b30 s3 pc3
 obtain ⟨eb1,e8,e0',eB⟩:=s54_eb_ok nds hNd
 have E3:=E2.frameT (fun r hr => rg3 r (by revert hr r;dc)) fun a ha h h' =>
  bOut mo3 ha fun r hr => by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl | rfl
   · dsimp only;om
   · dsimp only;rw [hs];om
 have E4:=E3.keepC rg4 (by dc) m4
 have S:LzSame nds (S54Own (s54T nds) i) s s4:=fun a ha h3 h4 h5 => by
  refine (m4 _).trans ((bOut mo3 ha fun r hr => ?_).trans ((m2 _).trans ((St a ha h3 h4 fun h6 => h5 ?_).trans (m1 _))))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · dsimp only
      by_contra h7
      exact h5 (Or.inr ⟨hNd,Or.inl ⟨by om,by omega⟩⟩)
    · dsimp only
      by_contra h7
      exact h5 (Or.inl ⟨by om,by omega⟩)
  · exact Or.inl ⟨by om,by omega⟩
 have SJ:LzSame nds (JA nds i) s s4:=S.mono fun a h => Or.inl h
 have kid:=jm_kids_of_same h1 hi S (fun a h => h)
 refine (AmtS.steps (k1:=14) (K:=0) (run2.trans (run3.trans run4)) (by om) (AmtS.pure ?_)).mono (by om)
  (fun _ _ _ _ _ h => h)
 refine ⟨rfl,pc4,?_⟩
 refine ⟨E4,⟨(rg4 _ (by dc)).trans A3.1.1,(rg4 _ (by dc)).trans A3.1.2⟩,?_,?_,h.same.trans SJ,
  jm_markZ h.mark SJ (fun a ha => jm_JA h1 hi ha),N3.frameZ hNd (fun a _ => m4 _),?_,?_,
  h.mi.ask hn (by simp only [ixs,eli,eri]),h.kv.fr h1 hi kid,h.nlX,h.nrY,h.st64⟩
 · exact (((h.regs.trans (rpA rg1) (fun _ h => h) (fun _ h => h)).trans Kt.1 (fun _ h => h) (fun _ h => h)).trans
    (rpA (rg2.trans rg3 (c:=[.x1,.x5,.x6,.x13,.x25]) (by dc) (by dc))) (fun _ h => h) (fun _ h => h)).trans (rpA rg4) (fun _ h => h) (fun _ h => h)
 · have a2:MemEqOutside (S54Wr (s54T nds)) s0 s2:=fun a ha => (m2 a).trans ((Kt.2 a ha).trans ((m1 a).trans (h.mem a ha)))
   have a3:=jm_memW a2 mo3 (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · dsimp only;om
    · dsimp only;rw [hs];om)
   exact fun a ha => (m4 a).trans (a3 a ha)
 · refine (m4 _).trans ((bOut mo3 (by rw [hs];om) fun r hr => ?_).trans ((m2 _).trans ((St _ (by rw [hs];om)
    (by unfold Scr;simp only [s54T,S54_SP_F,KG_SP69];rw [hs];om) (by unfold LzNz;rw [hs];om) (by om)).trans
    ((m1 _).trans h.wst))))
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl | rfl
   · dsimp only;rw [hs];om
   · dsimp only;om
 · refine jm_wait_fr h1 hi Wt hqr fun a ha => ?_
   have haM:a < MEMORY_BYTES:=by
    rcases ha with ha | ha
    · rw [hs] at ha;om
    · exact (s54Own_scr nds (by have:=Nat.mod_lt st (show 2 > 0 by om);om) ha).2
   refine (m4 _).trans ((bOut mo3 haM fun r hr => ?_).trans (m2 _))
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases ha with ha | ha
   · rcases hr with rfl | rfl
     · dsimp only;rw [hs] at ha;have:=s54_eb_ok nds hNd;om
     · dsimp only;om
   · have hc:2*i+st % 2 < 824:=by have:=Nat.mod_lt st (show 2 > 0 by om);om
     by_contra hc'
     have hO:S54Own (s54T nds) i a:=by
      rcases hr with rfl | rfl
      · exact Or.inr ⟨hNd,Or.inl ⟨by dsimp only at hc';om,by dsimp only at hc';omega⟩⟩
      · exact Or.inl ⟨by dsimp only at hc';om,by dsimp only at hc';omega⟩
     have:=s54T_sep nds _ _ a (by om) hc (by om) (by om) ha hO
     om
set_option maxHeartbeats 8000000 in
theorem jm_skip {nds:List (List Node)} {i rd nl nr st:Nat} {l r:PSt}
    {es:List PEnt} {s0 s:MachineState} (h1:2 ≤ i) (hi:i < 412)
    (h:JM nds i rd nl nr l.es r.es s0 s es st []) (hpc:s.pc=ad MB 100) (hn:es.length < (s54T nds).cap i)
    (hlt:st < nl+nr) (hsk:¬ st / 2 < if st % 2=0 then nl else nr) :
    ∃ t k,k ≤ 30 /\ SafeSteps s54KgImage s k k t /\ t.pc=ad MB 100 /\
     JM nds i rd nl nr l.es r.es s0 t es (st+1) (newP ((s54T nds).bt (2*i)) (l.es.take nl) (r.es.take nr) st):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have hNd:(s54T nds).Nd i:=⟨h1,by change i < 2*412;omega⟩
 rw [jm_newP_skip (β:=(s54T nds).bt (2*i)) (X:=l.es) (Y:=r.es) hsk]
 have rl:=h.kv.rl
 have rr:=h.kv.rr
 have rcl:=(s54_room_le nds (i:=2*i) ⟨by om,by change _ < 2*412;omega⟩).1
 have rcr:=(s54_room_le nds (i:=2*i+1) ⟨by om,by change _ < 2*412;omega⟩).1
 have nlX:=h.nlX
 have nrY:=h.nrY
 have hlen:=h.node.room
 have cpi:=(s54_room_le nds hNd).1
 obtain ⟨e0,ps,hqps,w16,w24,wch⟩:=h.wait
 obtain rfl:ps=[]:=by cases ps with | nil => rfl | cons _ _ => simp at hqps
 have st64:st+1 < 2 ^ 64:=by om
 obtain ⟨s1,k1,hk1,run1,pc1,E1,A1,rg1,m1⟩:=jm_head hpc h.env (by om) hi h.at_ h.node.cnt (by om) w24 (by simp [hd1])
 rw [if_neg (by om),if_pos (by simp [hd1])] at pc1
 obtain ⟨s2,k2,hk2,run2,pc2,x5,-,rg2,m2⟩:=jm_mid pc1 E1 (by om) hi A1.1 A1.2.1 ((m1 _).trans h.wst) (by om)
  ((m1 _).trans h.kv.cl) ((m1 _).trans h.kv.cr) (by om)
 rw [if_neg (by om),if_neg hsk] at pc2
 have x24:s2.getReg .x24=W64 (Tab.sa i):=(rg2 _ (by dc)).trans A1.2.1
 obtain ⟨s3,run3,pc3,rg3,m3⟩:=jm_b19 s2 pc2 (by
  rw [x24,show (8#64:Word)=W64 8 from rfl,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];have:VM_LO=0xf80000:=rfl;om))
 have m12:∀ a,s2.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 have m3':∀ a,a < MEMORY_BYTES -> a ≠ Tab.sa i+8 -> s3.getMem (W64 a)=s.getMem (W64 a):=fun a ha hne => by
  rw [m3,x24,show (8#64:Word)=W64 8 from rfl,ad8,if_neg (ne' ha.le (by rw [hs];om) hne),m12]
 have w8:s3.getMem (W64 (Tab.sa i+8))=W64 (st+1):=by
  rw [m3,x24,show (8#64:Word)=W64 8 from rfl,ad8,if_pos rfl,x5,show (1#64:Word)=W64 1 from rfl,ad8]
 have m3w:∀ a:Word,a.toNat ≠ Tab.sa i+8 -> s3.getMem a=s.getMem a:=fun a ha => by
  rw [m3,x24,show (8#64:Word)=W64 8 from rfl,ad8,if_neg (fun he => ha (by rw [he,tn (by rw [hs];om)])),m12]
 have S:LzSame nds (S54Own (s54T nds) i) s s3:=fun a ha _ _ h5 =>
  m3' a ha fun he => h5 (Or.inl ⟨by om,by omega⟩)
 have SJ:LzSame nds (JA nds i) s s3:=S.mono fun a h => Or.inl h
 have K:=h.kv.fr (by om) hi (jm_kids_of_same (by om) hi S (fun a h => h))
 have rgS:RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x24,.x25,.x28,.x29] s s3 :=
  (rg1.trans rg2 (c:=[.x1,.x5,.x6,.x7,.x10,.x24,.x25,.x28,.x29]) (by dc) (by dc)).trans rg3 (by dc) (by dc)
 have rg:RegsPreserved allClob s s3 :=
  ((rpA rg1).trans (rpA rg2) (fun _ h => h) (fun _ h => h)).trans (rpA rg3) (fun _ h => h) (fun _ h => h)
 have nmi:MoreI ((s54T nds).cap i) nl nr es (st+1) []:=by
  have a1:(l.es.take nl).length=nl:=by rw [List.length_take];om
  have a2:(r.es.take nr).length=nr:=by rw [List.length_take];om
  have:=(a1 ▸ a2 ▸ h.mi:MoreI _ (l.es.take nl).length (r.es.take nr).length es st []).read (b:=(s54T nds).bt (2*i))
  rw [jm_newP_skip hsk,a1,a2] at this
  exact this
 refine ⟨s3,k1+k2+3,by om,(run1.trans run2).trans run3,pc3,?_⟩
 refine ⟨h.env.frameB (fun r hr => rgS r (by revert hr r;dc)) (fun a ha h' => m3' a ha (by rw [hs];om)),
  ⟨(rgS _ (by dc)).trans h.at_.1,(rgS _ (by dc)).trans h.at_.2⟩,h.regs.trans rg (fun _ h => h) (fun _ h => h),
  fun a ha => (m3w a (by have:=ha (0x110000,S54_TAB_HI) (by simp [S54Wr]);have:S54_TAB_HI=0xddf000:=rfl;rw [hs];om)).trans (h.mem a ha),
  h.same.trans SJ,jm_markZ h.mark SJ (fun a ha => jm_JA (by om) hi ha),
  h.node.frameW hNd (fun a ho h' => m3' a (s54Own_scr nds (by om) ho).2 (fun he => h' ⟨by om,by omega⟩)),
  w8,⟨e0,[],rfl,(m3' _ (by rw [hs];om) (by om)).trans w16,(m3' _ (by rw [hs];om) (by om)).trans w24,trivial⟩,
  nmi,⟨K.sw,K.el,K.er,fun h2 => ?_,fun h2 => ?_,K.ul,K.ur,K.bl,K.br,K.rl,K.rr,K.c0l,K.c0r⟩,h.nlX,h.nrY,by omega⟩
 · rw [show min ((st+1+1) / 2) nl=min ((st+1) / 2) nl by split_ifs at hsk <;> om];exact K.kl h2
 · rw [show min ((st+1) / 2) nr=min (st / 2) nr by split_ifs at hsk <;> om];exact K.kr h2
set_option maxHeartbeats 16000000 in
theorem jm_rdr {nds:List (List Node)} {i rd nl nr st:Nat} {l r:PSt}
    {es:List PEnt} {s0 s:MachineState} (h1:2 ≤ i) (hi:i < 412)
    (h:JM nds i rd nl nr l.es r.es s0 s es st []) (hpc:s.pc=ad MB 100) (hn:es.length < (s54T nds).cap i)
    (hlt:st < nl+nr) (hrd:st / 2 < if st % 2=0 then nl else nr) :
    ∃ t k cyc,k ≤ 110 /\ SafeSteps s54KgImage s k cyc t /\ t.pc=ad MB 100 /\
     JM nds i rd nl nr l.es r.es s0 t es (st+1) (newP ((s54T nds).bt (2*i)) (l.es.take nl) (r.es.take nr) st):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hNd:(s54T nds).Nd i:=⟨h1,by change i < 2*412;omega⟩
 have n1:(s54T nds).Nd (2*i):=⟨by om,by change _ < 2*412;omega⟩
 have n2:(s54T nds).Nd (2*i+1):=⟨by om,by change _ < 2*412;omega⟩
 have rl:=h.kv.rl
 have rr:=h.kv.rr
 have rcl:=(s54_room_le nds n1).1
 have rcr:=(s54_room_le nds n2).1
 have nlX:=h.nlX
 have nrY:=h.nrY
 have hlen:=h.node.room
 have cpi:=(s54_room_le nds hNd).1
 have st2:st % 2 < 2:=Nat.mod_lt _ (by om)
 obtain ⟨e0,ps,hqps,w16,w24,wch⟩:=h.wait
 obtain rfl:ps=[]:=by cases ps with | nil => rfl | cons _ _ => simp at hqps
 obtain ⟨s1,k1,hk1,run1,pc1,E1,A1,rg1,m1⟩:=jm_head hpc h.env (by om) hi h.at_ h.node.cnt (by om) w24 (by simp [hd1])
 rw [if_neg (by om),if_pos (by simp [hd1])] at pc1
 obtain ⟨s2,k2,hk2,run2,pc2,x5,x106,rg2,m2⟩:=jm_mid pc1 E1 (by om) hi A1.1 A1.2.1 ((m1 _).trans h.wst) (by om)
  ((m1 _).trans h.kv.cl) ((m1 _).trans h.kv.cr) (by om)
 rw [if_neg (by om),if_pos hrd] at pc2
 obtain ⟨x10,x6⟩:=x106 hlt
 obtain ⟨s3,⟨run3,pc3,rg3,m3⟩,y8,y9⟩:=jm_b22 s2 pc2
 have z8:s3.getReg .x8=W64 (2*i+st % 2):=by
  rw [y8,x6,(rg2 _ (by dc)).trans A1.1.1,show ((1#64:Word).toNat % 64)=1 from rfl,lz_shl1 i (by om),ad8]
 have z9:s3.getReg .x9=W64 ((s54T nds).row (2*i+st % 2)):=by
  rw [y9,(rg2 _ (by dc)).trans A1.1.2,show (64#64:Word)=W64 64 from rfl,ad8]
  congr 1
  show 0xfffd30+64*i.log2+64=0xfffd30+64*(2*i+st % 2).log2
  rw [log2_kid54 (by om) st2];ring
 obtain ⟨s4,run4,pc4,ra4,rg4,m4⟩:=bcall (k:=125) (w:=0x788000ef#32) (off:=1928#21) (tgt:=S54_PC_ms_read)
  (by dc) (by dc) rfl (by dc) s3 pc3
 have m14:∀ a,s4.getMem a=s.getMem a:=fun a => (m4 a).trans ((m3 a).trans ((m2 a).trans (m1 a)))
 have rg14:RegsPreserved [.x1,.x5,.x6,.x7,.x8,.x9,.x10,.x24,.x25,.x28,.x29] s s4 :=
  (((rg1.trans rg2 (c:=[.x1,.x5,.x6,.x7,.x10,.x24,.x25,.x28,.x29]) (by dc) (by dc)).trans rg3
   (c:=[.x1,.x5,.x6,.x7,.x8,.x9,.x10,.x24,.x25,.x28,.x29]) (by dc) (by dc)).trans rg4 (by dc) (by dc))
 have E4:=h.env.keepC rg14 (by dc) m14
 have hN:S54NodeK (s54T nds) s4 (2*i+st % 2) (st / 2) (if st % 2=0 then l.es else r.es):=by
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · simp only [h0,if_pos] at hrd ⊢
    have:=(h.kv.kl h1).frameW n1 fun a _ _ => m14 _
    rwa [show min ((st+1) / 2) nl=st / 2 by om] at this
  · simp only [h0,if_neg (show ¬ (1=0) by om)] at hrd ⊢
    have:=(h.kv.kr h1).frameW n2 fun a _ _ => m14 _
    rwa [show min (st / 2) nr=st / 2 by om] at this
 have hD:S54NodeK (s54T nds) s4 (2*i+(st+1) % 2) (if st % 2=0 then min (st / 2) nr else min (st / 2+1) nl)
     (if st % 2=0 then r.es else l.es):=by
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · simp only [h0,if_pos,show (st+1) % 2=1 by om]
    exact (h.kv.kr h1).frameW n2 fun a _ _ => m14 _
  · simp only [h0,if_neg (show ¬ (1=0) by om),show (st+1) % 2=0 by om,Nat.add_zero]
    have:=(h.kv.kl h1).frameW n1 fun a _ _ => m14 _
    rwa [show min ((st+1) / 2) nl=min (st / 2+1) nl by om] at this
 have hj:st / 2 < (if st % 2=0 then l.es else r.es).length:=by split_ifs at hrd ⊢ <;> om
 obtain ⟨s5,k5,c5,hk5,run5,pc5,A5,N5,D5,st5,W5,rg5,fr5,mo5,ub5,sf5⟩ :=
  jm_read pc4 E4 (p:=i) (c:=2*i+st % 2) (d:=2*i+(st+1) % 2) (j:=st / 2) (n:=es.length) (st:=st)
   (by om) hi rfl rfl ⟨(rg4 _ (by dc)).trans z8,(rg4 _ (by dc)).trans z9⟩ ((rg4 _ (by dc)).trans ((rg3 _ (by dc)).trans x10))
   ((m14 _).trans h.node.cnt) ((m14 _).trans h.wst) (by om) h1 hN hj hD
 rw [ra4] at pc5
 obtain ⟨s6,⟨run6,pc6,rg6,m6⟩⟩:=jm_b26 s5 pc5
 have hcN:(s54T nds).Nd (2*i+st % 2):=⟨by om,by change _ < 2*412;omega⟩
 have hF:(s54T nds).F=0xfffca0:=rfl
 have hdN:(s54T nds).Nd (2*i+(st+1) % 2):=⟨by om,by have:=Nat.mod_lt (st+1) (show 2 > 0 by om);change _ < 2*412;omega⟩
 have F:∀ a,a < MEMORY_BYTES -> ¬ (0xfffca0+112 ≤ a /\ a < 0xfffca0+144) ->
     ¬ (S54Own (s54T nds) (2*i+st % 2) a /\ ¬ (Tab.sa (2*i+st % 2) ≤ a /\ a < Tab.sa (2*i+st % 2)+32)) ->
     ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+32) -> s6.getMem (W64 a)=s.getMem (W64 a) :=
  fun a ha h2 h3 h4 => (m6 _).trans ((fr5 a ha h2 h3 h4).trans (m14 _))
 have SJ:LzSame nds (JA nds i) s s6:=fun a ha hS hZ hA => F a ha
  (fun h' => hS (Or.inr ⟨by rw [hF];om,by rw [hF];omega⟩))
  (fun ⟨h',_⟩ => hA (by rcases Nat.mod_two_eq_zero_or_one st with h0 | h0 <;> rw [h0] at h' <;> simp only [JA] <;> tauto))
  (fun h' => hA (Or.inl (Or.inl ⟨by om,by omega⟩)))
 have FD:∀ a,S54Own (s54T nds) (2*i+(st+1) % 2) a -> s6.getMem (W64 a)=s.getMem (W64 a):=by
  intro a ho
  obtain ⟨sc,ha⟩:=s54Own_scr nds (by om) ho
  refine F a ha (fun h' => sc (Or.inr ⟨by rw [hF];om,by rw [hF];omega⟩))
   (fun ⟨h',_⟩ => ?_) (fun h' => ?_)
  · have:=s54T_sep nds _ _ a (by om) (by om) (by om) (by om) h' ho
    om
  · have:=s54T_sep nds _ i a (by om) (by om) (by om) (by om) ho (Or.inl ⟨by om,by omega⟩)
    have:=Nat.mod_lt (st+1) (show 2 > 0 by om)
    om
 have FI:∀ a,S54Own (s54T nds) i a -> ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+32) ->
     s6.getMem (W64 a)=s.getMem (W64 a):=by
  intro a ho hx
  obtain ⟨sc,ha⟩:=s54Own_scr nds (by om) ho
  refine F a ha (fun h' => sc (Or.inr ⟨by rw [hF];om,by rw [hF];omega⟩))
   (fun ⟨h',_⟩ => ?_) hx
  have:=s54T_sep nds _ i a (by om) (by om) (by om) (by om) h' ho
  om
 have rg:RegsPreserved allClob s s6 :=
  ((rpA rg14).trans (rpA rg5) (fun _ h => h) (fun _ h => h)).trans (rpA rg6) (fun _ h => h) (fun _ h => h)
 have nmi:MoreI ((s54T nds).cap i) nl nr es (st+1) (newP ((s54T nds).bt (2*i)) (l.es.take nl) (r.es.take nr) st):=by
  have a1:(l.es.take nl).length=nl:=by rw [List.length_take];om
  have a2:(r.es.take nr).length=nr:=by rw [List.length_take];om
  have:=(a1 ▸ a2 ▸ h.mi:MoreI _ (l.es.take nl).length (r.es.take nr).length es st []).read (b:=(s54T nds).bt (2*i))
  rw [a1,a2] at this
  exact this
 have W6:WaitAt (s54T nds) s6 i (st+1) (newP ((s54T nds).bt (2*i)) (l.es.take nl) (r.es.take nr) st):=by
  have W:=lz_wait_same m6 W5
  rw [jm_btc nds (by om) hi st2] at W
  rw [jm_newP_read nlX nrY hrd]
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · simp only [h0,if_pos,show (st+1) % 2=1 by om] at W ⊢
    exact W
  · simp only [h0,if_neg (show ¬ (1=0) by om),show (st+1) % 2=0 by om,if_neg (show ¬ (0=1) by om)] at W ⊢
    rwa [show min (st / 2+1) nl=min (st / 2+1) nl from rfl] at W
 have N6:=N5.frameW hcN fun a _ _ => m6 _
 have D6:=D5.frameW hdN fun a _ _ => m6 _
 have sw6:∀ a,Tab.sa (2*i) ≤ a -> a < Tab.sa (2*i)+64 -> s6.getMem (W64 a)=s.getMem (W64 a):=by
  intro a a1 a2
  refine F a (by rw [hs] at a2;om) (by rw [hs] at a2;om) (fun ⟨ho,hx⟩ => hx ⟨?_,?_⟩) (by rw [hs,hs] at *;om)
  · have hO:S54Own (s54T nds) (2*i+(if a < Tab.sa (2*i)+32 then 0 else 1)) a:=by
     split_ifs with hh
     · exact Or.inl ⟨by om,by omega⟩
     · exact Or.inl ⟨by rw [hs,hs] at *;om,by rw [hs,hs] at *;omega⟩
    have:=s54T_sep nds _ _ a (by om) (by om) (by split_ifs <;> om) (by split_ifs <;> om) ho hO
    split_ifs at this with hh <;> rw [hs,hs] at*<;> om
  · have hO:S54Own (s54T nds) (2*i+(if a < Tab.sa (2*i)+32 then 0 else 1)) a:=by
     split_ifs with hh
     · exact Or.inl ⟨by om,by omega⟩
     · exact Or.inl ⟨by rw [hs,hs] at *;om,by rw [hs,hs] at *;omega⟩
    have:=s54T_sep nds _ _ a (by om) (by om) (by split_ifs <;> om) (by split_ifs <;> om) ho hO
    split_ifs at this with hh <;> rw [hs,hs] at*<;> om
 have sfc:SameF 48 s s6 ((s54T nds).eb (2*i+st % 2)) (if st % 2=0 then l.es else r.es).length:=fun k hk => by
  have e1:fld 48 s6 ((s54T nds).eb (2*i+st % 2)) k=fld 48 s5 ((s54T nds).eb (2*i+st % 2)) k:=by
   unfold fld Sr.lw;rw [m6]
  have e2:fld 48 s4 ((s54T nds).eb (2*i+st % 2)) k=fld 48 s ((s54T nds).eb (2*i+st % 2)) k:=by
   unfold fld Sr.lw;rw [m14]
  rw [e1,sf5 k hk,e2]
 have ubc:∀ a,(s54T nds).ub (2*i+st % 2) ≤ a -> a < (s54T nds).ub (2*i+st % 2)+8*s54Alloc (2*i+st % 2) ->
     s6.getMem (W64 a)=s.getMem (W64 a):=fun a a1 a2 => (m6 _).trans ((ub5 a a1 a2).trans (m14 _))
 have sfd:∀ {Z:List PEnt},Z.length ≤ (s54T nds).room (2*i+(st+1) % 2) ->
     SameF 48 s s6 ((s54T nds).eb (2*i+(st+1) % 2)) Z.length:=fun hZ k hk =>
  fld_congr (fun a b1 b2 => FD a (Or.inr ⟨hdN,Or.inl ⟨b1,by omega⟩⟩)) hk
 have ubd:∀ a,(s54T nds).ub (2*i+(st+1) % 2) ≤ a -> a < (s54T nds).ub (2*i+(st+1) % 2)+8*s54Alloc (2*i+(st+1) % 2) ->
     s6.getMem (W64 a)=s.getMem (W64 a):=fun a a1 a2 => FD a (Or.inr ⟨hdN,Or.inr (Or.inr ⟨a1,a2⟩)⟩)
 have K:JK nds i nl nr l.es r.es s0 s6 (st+1):=by
  have K0:=h.kv
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · simp only [h0,if_pos,Nat.add_zero,show (st+1) % 2=1 by om] at N6 D6 sfc ubc sfd ubd hrd hj
    refine ⟨fun a a1 a2 => (sw6 a a1 a2).trans (K0.sw a a1 a2),N6.ents,D6.ents,fun _ => ?_,fun _ => ?_,
     fun k hk => (sfc k hk).trans (K0.ul k hk),fun k hk => (sfd rr k hk).trans (K0.ur k hk),
     fun a a1 a2 => (ubc a a1 a2).trans (K0.bl a a1 a2),fun a a1 a2 => (ubd a a1 a2).trans (K0.br a a1 a2),rl,rr,K0.c0l,K0.c0r⟩
    · rwa [show min ((st+1+1) / 2) nl=st / 2+1 by om]
    · rwa [show min ((st+1) / 2) nr=min (st / 2) nr by om]
  · simp only [h0,if_neg (show ¬ (1=0) by om),show (st+1) % 2=0 by om,Nat.add_zero] at N6 D6 sfc ubc sfd ubd hrd hj
    refine ⟨fun a a1 a2 => (sw6 a a1 a2).trans (K0.sw a a1 a2),D6.ents,N6.ents,fun _ => ?_,fun _ => ?_,
     fun k hk => (sfd rl k hk).trans (K0.ul k hk),fun k hk => (sfc k hk).trans (K0.ur k hk),
     fun a a1 a2 => (ubd a a1 a2).trans (K0.bl a a1 a2),fun a a1 a2 => (ubc a a1 a2).trans (K0.br a a1 a2),rl,rr,K0.c0l,K0.c0r⟩
    · rwa [show min ((st+1+1) / 2) nl=min (st / 2+1) nl by om]
    · rwa [show min ((st+1) / 2) nr=st / 2+1 by om]
 refine ⟨s6,k1+k2+3+1+k5+1,k1+k2+3+1+c5+1,by om,
  ((((run1.trans run2).trans run3).trans run4).trans run5).trans run6,pc6,?_⟩
 refine ⟨?_,⟨(rg6 _ (by dc)).trans A5.1.1,(rg6 _ (by dc)).trans A5.1.2⟩,h.regs.trans rg (fun _ h => h) (fun _ h => h),
  fun a ha => (m6 a).trans ((mo5 a ha).trans ((m14 a).trans (h.mem a ha))),h.same.trans SJ,
  jm_markZ h.mark SJ (fun a ha => jm_JA (by om) hi ha),h.node.frameW hNd FI,(m6 _).trans st5,W6,nmi,K,
  nlX,nrY,by omega⟩
 refine (E4.frameT (fun r hr => rg5 r (by revert hr r;dc)) fun a ha h' h'' => fr5 a ha h'' ?_ ?_).keepC rg6 (by dc) m6
 · rintro ⟨ho,-⟩;have:=s54Own_range nds (by om) ho;om
 · rw [hs];om
def JE (nds:List (List Node)) (i rd nl nr:Nat) (X Y:List PEnt) (s0 u:MachineState) (F:List PEnt):Prop :=
 u.pc=ad MB 131 /\ AtS (s54T nds) u i F.length /\ ∃ st q,JM nds i rd nl nr X Y s0 u F st q
theorem jm_exit_head {nds:List (List Node)} {i rd nl nr st:Nat} {X Y:List PEnt} {es:List PEnt}
    {q:List (Nat × Nat)} {s0 s:MachineState} (h1:2 ≤ i) (hi:i < 412)
    (h:JM nds i rd nl nr X Y s0 s es st q) (hpc:s.pc=ad MB 100) (hn:(s54T nds).cap i ≤ es.length) :
    ∃ t k,k ≤ 11 /\ SafeSteps s54KgImage s k k t /\ JE nds i rd nl nr X Y s0 t es:=by
 have hNd:(s54T nds).Nd i:=⟨h1,by change i < 2*412;omega⟩
 have hlen:=h.node.room
 have cpi:=(s54_room_le nds hNd).1
 have n1:(s54T nds).Nd (2*i):=⟨by om,by change _ < 2*412;omega⟩
 have n2:(s54T nds).Nd (2*i+1):=⟨by om,by change _ < 2*412;omega⟩
 have rcl:=(s54_room_le nds n1).1
 have rcr:=(s54_room_le nds n2).1
 have:=h.kv.rl
 have:=h.kv.rr
 have:=h.nlX
 have:=h.nrY
 obtain ⟨e0,ps,hqps,w16,w24,wch⟩:=h.wait
 have hp:hd1 ps < 2 ^ 64:=by
  cases ps with
  | nil => simp [hd1]
  | cons j ps' =>
   simp only [hd1]
   have:=h.mi.rng
   simp only [List.map_cons] at hqps
   subst hqps
   have:=this _ (List.mem_append_right _ List.mem_cons_self)
   split_ifs at this <;> (dsimp only at this;om)
 obtain ⟨t,k,hk,run,pc,E,A,rg,m⟩:=jm_head hpc h.env (by om) hi h.at_ h.node.cnt (by om) w24 hp
 rw [if_pos hn] at pc
 have S:LzSame nds (JA nds i) s t:=LzSame.of_eq m
 refine ⟨t,k,hk,run,pc,A,st,q,E,A.1,h.regs.trans (rpA rg) (fun _ h => h) (fun _ h => h),
  fun a ha => (m a).trans (h.mem a ha),h.same.trans S,jm_markZ h.mark S (fun a ha => jm_JA (by om) hi ha),h.node.frameZ hNd (fun a _ => m _),
  (m _).trans h.wst,lz_wait_same m h.wait,h.mi,h.kv.fr (by om) hi (fun _ _ a _ => m _),h.nlX,h.nrY,h.st64⟩
theorem jm_exit_mid {nds:List (List Node)} {i rd nl nr st:Nat} {X Y:List PEnt} {es:List PEnt}
    {s0 s:MachineState} (h1:2 ≤ i) (hi:i < 412)
    (h:JM nds i rd nl nr X Y s0 s es st []) (hpc:s.pc=ad MB 100) (hn:es.length < (s54T nds).cap i) (hs:nl+nr ≤ st) :
    ∃ t k,k ≤ 23 /\ SafeSteps s54KgImage s k k t /\ JE nds i rd nl nr X Y s0 t es:=by
 have hNd:(s54T nds).Nd i:=⟨h1,by change i < 2*412;omega⟩
 have hlen:=h.node.room
 have cpi:=(s54_room_le nds hNd).1
 have n1:(s54T nds).Nd (2*i):=⟨by om,by change _ < 2*412;omega⟩
 have n2:(s54T nds).Nd (2*i+1):=⟨by om,by change _ < 2*412;omega⟩
 have rcl:=(s54_room_le nds n1).1
 have rcr:=(s54_room_le nds n2).1
 have:=h.kv.rl
 have:=h.kv.rr
 have:=h.nlX
 have:=h.nrY
 have:=h.st64
 obtain ⟨e0,ps,hqps,w16,w24,wch⟩:=h.wait
 obtain rfl:ps=[]:=by cases ps with | nil => rfl | cons _ _ => simp at hqps
 obtain ⟨s1,k1,hk1,run1,pc1,E1,A1,rg1,m1⟩:=jm_head hpc h.env (by om) hi h.at_ h.node.cnt (by om) w24 (by simp [hd1])
 rw [if_neg (by om),if_pos (by simp [hd1])] at pc1
 obtain ⟨t,k2,hk2,run2,pc2,-,-,rg2,m2⟩:=jm_mid pc1 E1 (by om) hi A1.1 A1.2.1 ((m1 _).trans h.wst) (by om)
  ((m1 _).trans h.kv.cl) ((m1 _).trans h.kv.cr) (by om)
 rw [if_pos hs] at pc2
 have m:∀ a,t.getMem a=s.getMem a:=fun a => (m2 a).trans (m1 a)
 have rg:RegsPreserved [.x1,.x5,.x6,.x7,.x10,.x24,.x25,.x28,.x29] s t :=
  rg1.trans rg2 (by dc) (by dc)
 have S:LzSame nds (JA nds i) s t:=LzSame.of_eq m
 refine ⟨t,k1+k2,by om,run1.trans run2,pc2,
  ⟨⟨(rg2 _ (by dc)).trans A1.1.1,(rg2 _ (by dc)).trans A1.1.2⟩,(rg2 _ (by dc)).trans A1.2.1,(rg2 _ (by dc)).trans A1.2.2⟩,
  st,[],E1.keepC rg2 (by dc) m2,⟨(rg _ (by dc)).trans h.at_.1,(rg _ (by dc)).trans h.at_.2⟩,
  h.regs.trans (rpA rg) (fun _ h => h) (fun _ h => h),
  fun a ha => (m a).trans (h.mem a ha),h.same.trans S,jm_markZ h.mark S (fun a ha => jm_JA (by om) hi ha),h.node.frameZ hNd (fun a _ => m _),
  (m _).trans h.wst,lz_wait_same m ⟨e0,[],hqps,w16,w24,wch⟩,h.mi,h.kv.fr (by om) hi (fun _ _ a _ => m _),h.nlX,h.nrY,h.st64⟩
set_option maxHeartbeats 8000000 in
theorem jm_loop {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {i rd nl nr k x:Nat} {l r:PSt}
    {s0:MachineState} (h1:2 ≤ i) (hi:i < 412) (hq:IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2) :
    ∀ (fuel:Nat) (es:List PEnt) (st:Nat) (q:List (Nat × Nat)) (s:MachineState),
     JM nds i rd nl nr l.es r.es s0 s es st q -> s.pc=ad MB 100 ->
     ((s54T nds).cap i - es.length)+(nl+nr - st) ≤ fuel ->
     AmtS s (moreP c ((s54T nds).bt (2*i)) ((s54T nds).cap i) k x l r (l.es.take nl) (r.es.take nr) fuel es st q)
      (cE54*((s54T nds).cap i - es.length)+cH54*(nl+nr - st)+30)
      fun u F _ m => JE nds i rd nl nr l.es r.es s0 u F /\ F.length=es.length+m:=by
 have hNd:(s54T nds).Nd i:=⟨h1,by change i < 2*412;omega⟩
 intro fuel
 induction fuel with
 | zero =>
  intro es st q s h hpc hf
  obtain ⟨t,k,hk,run,J⟩:=jm_exit_head h1 hi h hpc (by om)
  simp only [moreP]
  exact (AmtS.steps (k1:=30) (K:=0) run (by om) (AmtS.pure ⟨J,rfl⟩)).mono (by om) fun _ _ _ _ _ h => h
 | succ fuel IH =>
  intro es st q s h hpc hf
  simp only [moreP]
  by_cases hn:(s54T nds).cap i ≤ es.length
  · rw [if_pos hn]
    obtain ⟨t,k,hk,run,J⟩:=jm_exit_head h1 hi h hpc hn
    exact (AmtS.steps (k1:=30) (K:=0) run (by om) (AmtS.pure ⟨J,rfl⟩)).mono (by om) fun _ _ _ _ _ h => h
  rw [if_neg hn]
  cases q with
  | cons p q =>
   dsimp only
   refine AmtS.bind (jm_ask plain (by om) hi hq h hpc (by om)) (by simp only [cE54,cH54];om) ?_
   rintro t e κ m hκ ⟨rfl,pct,Jt⟩
   have hl:=Jt.mi.len
   simp only [List.length_append,List.length_singleton] at hl
   refine (IH (es ++ [e]) st q t Jt pct (by simp only [List.length_append,List.length_singleton];om)).mono
    (by simp only [List.length_append,List.length_singleton,cE54,cH54];om) fun u F _ _ _ ⟨J,hF⟩ => ⟨J,?_⟩
   simp only [List.length_append,List.length_singleton] at hF;om
  | nil =>
   dsimp only
   have a1:(l.es.take nl).length=nl:=by rw [List.length_take];have:=h.nlX;om
   have a2:(r.es.take nr).length=nr:=by rw [List.length_take];have:=h.nrY;om
   rw [a1,a2]
   by_cases hs:st < nl+nr
   · rw [if_pos hs]
     by_cases hrd:st / 2 < if st % 2=0 then nl else nr
     · obtain ⟨t,k',cyc,hk,run,pct,Jt⟩:=jm_rdr h1 hi h hpc (by om) hs hrd
       exact (AmtS.steps (k1:=110) run hk (IH es (st+1) _ t Jt pct (by om))).mono
        (by simp only [cE54,cH54];om) fun _ _ _ _ _ h => h
     · obtain ⟨t,k',hk,run,pct,Jt⟩:=jm_skip h1 hi h hpc (by om) hs hrd
       exact (AmtS.steps (k1:=110) run (by om) (IH es (st+1) _ t Jt pct (by om))).mono
        (by simp only [cE54,cH54];om) fun _ _ _ _ _ h => h
   · rw [if_neg hs]
     obtain ⟨t,k',hk,run,J⟩:=jm_exit_mid h1 hi h hpc (by om) (by om)
     exact (AmtS.steps (k1:=30) (K:=0) run (by om) (AmtS.pure ⟨J,rfl⟩)).mono (by om) fun _ _ _ _ _ h => h
shrincs_block uA0:=rawRun {} ((CODE_ms_search.drop 131).take 1) 0x1000#64 1
shrincs_block uA:=rawRun {} ((CODE_ms_search.drop 132).take 6) 0x1000#64 6
shrincs_block uZ:=rawRun {} ((CODE_ms_search.drop 138).take 3) 0x1000#64 3
shrincs_block uC:=rawRun {} ((CODE_ms_search.drop 142).take 7) 0x1000#64 7
shrincs_block uE1:=rawRun {} ((CODE_ms_search.drop 163).take 1) 0x1000#64 1
shrincs_block uL:=rawRun {} ((CODE_ms_search.drop 150).take 10) 0x1000#64 10
shrincs_block uD:=rawRun {} ((CODE_ms_search.drop 160).take 2) 0x1000#64 2
shrincs_block uE:=rawRun {} ((CODE_ms_search.drop 163).take 2) 0x1000#64 2
shrincs_block uLb:=rawRun {} ((CODE_ms_search.drop 149).take 1) 0x1000#64 1
shrincs_block uE4:=rawRun {} ((CODE_ms_search.drop 164).take 1) 0x1000#64 1
shrincs_block uF:=rawRun {} ((CODE_ms_search.drop 165).take 1) 0x1000#64 1
shrincs_block uG:=rawRun {} ((CODE_ms_search.drop 167).take 1) 0x1000#64 1
shrincs_block uH:=rawRun {} ((CODE_ms_search.drop 169).take 3) 0x1000#64 3
shrincs_block uH2:=rawRun {} ((CODE_ms_search.drop 172).take 1) 0x1000#64 1
shrincs_block uI:=rawRun {} ((CODE_ms_search.drop 173).take 1) 0x1000#64 1
shrincs_block uJ:=rawRun {} ((CODE_ms_search.drop 175).take 2) 0x1000#64 2
shrincs_block uK:=rawRun {} ((CODE_ms_search.drop 178).take 3) 0x1000#64 3
shrincs_block uY:=rawRun {} ((CODE_ms_search.drop 181).take 2) 0x1000#64 2
shrincs_block uY2:=rawRun {} ((CODE_ms_search.drop 184).take 1) 0x1000#64 1
shrincs_block uM:=rawRun {} ((CODE_ms_search.drop 185).take 5) 0x1000#64 5
shrincs_block uM2:=rawRun {} ((CODE_ms_search.drop 190).take 4) 0x1000#64 4
shrincs_block uN:=rawRun {} ((CODE_ms_search.drop 195).take 4) 0x1000#64 4
shrincs_block uP:=rawRun {} ((CODE_ms_search.drop 200).take 1) 0x1000#64 1
shrincs_block uQ:=rawRun {} ((CODE_ms_search.drop 202).take 1) 0x1000#64 1
shrincs_block uR:=rawRun {} ((CODE_ms_search.drop 203).take 6) 0x1000#64 6
shrincs_block uS:=rawRun {} ((CODE_ms_search.drop 209).take 1) 0x1000#64 1
shrincs_block uT:=rawRun {} ((CODE_ms_search.drop 212).take 1) 0x1000#64 1
shrincs_block uU:=rawRun {} ((CODE_ms_search.drop 213).take 1) 0x1000#64 1
shrincs_block uV:=rawRun {} ((CODE_ms_search.drop 215).take 2) 0x1000#64 2
theorem ju_bA0 (s:MachineState) (hpc:s.pc=ad MB 131) (hv:safeAccessValid (s.getReg .x24+8#64) 8=true) :
    ∃ t,SafeSteps s54KgImage s 1 1 t /\ t.pc=ad MB 132 /\ RegsPreserved [] s t /\
     ∀ a,t.getMem a=if a=s.getReg .x24+8#64 then s.getReg .x25 else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc uA0 rfl (CodeAt.sub codeAt_ms_search 131 1 (by dc)) s hpc ?_,?_,
  SymState.regsPreserved rfl s _,fun a => ?_⟩
 · simp only [Result.obligsSafe,uA0.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv
 · rw [SPC];dsimp only [uA0.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGM,uA0.res,memEval,Addr.eval,E.eval,BinOp.eval]
   by_cases h:a=s.getReg .x24+8#64 <;> simp [h]
theorem ju_bA (s:MachineState) (hpc:s.pc=ad MB 132)
    (hv:safeAccessValid (s.getReg .x22+s.getReg .x8 <<< ((6#64:Word).toNat % 64)) 8=true) :
    ∃ t,LzBlk 6 138 [.x5,.x6] s t /\
     t.getReg .x5=s.getMem (s.getReg .x22+s.getReg .x8 <<< ((6#64:Word).toNat % 64)) <<< ((3#64:Word).toNat % 64)+1146880#64 /\
     t.getReg .x6=1146880#64:=by
 refine ⟨_,⟨symRun_safe_reloc uA rfl (CodeAt.sub codeAt_ms_search 132 6 (by dc)) s hpc (by
  simp only [Result.obligsSafe,uA.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ]
  exact hv),?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_,?_⟩
 · rw [SPC];dsimp only [uA.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uA.res,RegFile.get,E.eval,BinOp.eval,BVZ]
 · simp only [SGR,uA.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bZ (s:MachineState) (hpc:s.pc=ad MB 138) (hv:safeAccessValid (s.getReg .x6) 8=true) :
    ∃ t,SafeSteps s54KgImage s 3 3 t /\ t.pc=ad MB (if (s.getReg .x6+8#64).toNat < (s.getReg .x5).toNat then 138 else 141) /\
     RegsPreserved [.x6] s t /\ t.getReg .x6=s.getReg .x6+8#64 /\
     ∀ a,t.getMem a=if a=s.getReg .x6 then 0#64 else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc uZ rfl (CodeAt.sub codeAt_ms_search 138 3 (by dc)) s hpc ?_,?_,
  SymState.regsPreserved rfl s _,?_,fun a => ?_⟩
 · simp only [Result.obligsSafe,uZ.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ];exact hv
 · rw [SPC];dsimp only [uZ.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cU _ _) rfl rfl
 · simp only [SGR,uZ.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGM,uZ.res,memEval,Addr.eval,E.eval,BinOp.eval,BVZ]
theorem ju_bC (s:MachineState) (hpc:s.pc=ad MB 142) :
    ∃ t c,SafeSteps s54KgImage s 7 c t /\ t.pc=ad MB 149 /\
     RegsPreserved [.x5,.x6,.x7,.x30,.x31] s t /\ (∀ a,t.getMem a=s.getMem a) /\
     t.getReg .x5=s.getReg .x25 /\ t.getReg .x6=s.getReg .x13+s.getReg .x25*s.getReg .x18 /\
     t.getReg .x30=s.getReg .x25 <<< ((3#64:Word).toNat % 64)+1515520#64 /\ t.getReg .x31=1146880#64:=by
 refine ⟨_,_,symRun_safe_reloc uC rfl (CodeAt.sub codeAt_ms_search 142 7 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _,?_,?_,?_,?_⟩
 · rw [SPC];dsimp only [uC.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 all_goals simp only [SGR,uC.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bE1 (s:MachineState) (hpc:s.pc=ad MB 163) (v1:(s.getReg .x5).toNat % 8=0)
    (v2:safeAccessValid (s.getReg .x5) 4=true) :
    ∃ t,LzBlk 1 164 [.x27] s t /\ t.getReg .x27=(UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5)):=by
 refine ⟨_,⟨symRun_safe_reloc uE1 rfl (CodeAt.sub codeAt_ms_search 163 1 (by dc)) s hpc (by
  simp only [Result.obligsSafe,uE1.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ]
  exact ⟨v1,v2⟩),?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uE1.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uE1.res,RegFile.get,E.eval,BinOp.eval,BVZ]
theorem ju_bLb (s:MachineState) (hpc:s.pc=ad MB 149) :
    ∃ t,LzBlk 1 (if s.getReg .x5=0#64 then 160 else 150) [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc uLb rfl (CodeAt.sub codeAt_ms_search 149 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [uLb.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
theorem ju_bL (s:MachineState) (hpc:s.pc=ad MB 150) {w e:Word}
    (hw:s.getMem (s.getReg .x6+18446744073709551608#64)=w)
    (he:s.getReg .x31+(UnOp.ld LoadKind.hu 0).eval w <<< ((3#64:Word).toNat % 64)=e)
    (v1:safeAccessValid (s.getReg .x30+18446744073709551608#64) 8=true) (v2:safeAccessValid e 8=true)
    (v3:(s.getReg .x6).toNat % 8=0) (v4:safeAccessValid (s.getReg .x6+18446744073709551608#64) 2=true) :
    ∃ t,SafeSteps s54KgImage s 10 10 t /\ t.pc=ad MB 149 /\ RegsPreserved [.x5,.x6,.x28,.x29,.x30] s t /\
     t.getReg .x5=s.getReg .x5+18446744073709551615#64 /\ t.getReg .x6=s.getReg .x6+18446744073709551592#64 /\
     t.getReg .x30=s.getReg .x30+18446744073709551608#64 /\
     ∀ a,t.getMem a=if a=e then s.getReg .x5 else if a=s.getReg .x30+18446744073709551608#64 then s.getMem e else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc uL rfl (CodeAt.sub codeAt_ms_search 150 10 (by dc)) s hpc ?_,?_,
  SymState.regsPreserved rfl s _,?_,?_,?_,fun a => ?_⟩
 · simp only [Result.obligsSafe,uL.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ,hw,he]
   exact ⟨v1,v2,v3,v4⟩
 · rw [SPC];dsimp only [uL.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uL.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGR,uL.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGR,uL.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGM,uL.res,memEval,Addr.eval,E.eval,BinOp.eval,BVZ,hw,he]
theorem ju_bD (s:MachineState) (hpc:s.pc=ad MB 160) :
    ∃ t,LzBlk 2 162 [.x26,.x28] s t /\ t.getReg .x26=0#64 /\ t.getReg .x28=s.getReg .x8 <<< ((1#64:Word).toNat % 64):=by
 refine ⟨_,⟨symRun_safe_reloc uD rfl (CodeAt.sub codeAt_ms_search 160 2 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_,?_⟩
 · rw [SPC];dsimp only [uD.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 all_goals simp only [SGR,uD.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bE4 (s:MachineState) (hpc:s.pc=ad MB 164) :
    ∃ t,LzBlk 1 (if s.getReg .x27=0#64 then 217 else 165) [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc uE4 rfl (CodeAt.sub codeAt_ms_search 164 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [uE4.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
theorem ju_bF (s:MachineState) (hpc:s.pc=ad MB 165):∃ t,LzBlk 1 166 [.x14] s t /\ t.getReg .x14=1#64:=by
 refine ⟨_,⟨symRun_safe_reloc uF rfl (CodeAt.sub codeAt_ms_search 165 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uF.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uF.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bS (s:MachineState) (hpc:s.pc=ad MB 209):∃ t,LzBlk 1 210 [.x14] s t /\ t.getReg .x14=0#64:=by
 refine ⟨_,⟨symRun_safe_reloc uS rfl (CodeAt.sub codeAt_ms_search 209 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uS.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uS.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bG (s:MachineState) (hpc:s.pc=ad MB 167) :
    ∃ t,LzBlk 1 168 [.x10] s t /\ t.getReg .x10=s.getReg .x27+18446744073709551615#64:=by
 refine ⟨_,⟨symRun_safe_reloc uG rfl (CodeAt.sub codeAt_ms_search 167 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uG.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uG.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bU (s:MachineState) (hpc:s.pc=ad MB 213) :
    ∃ t,LzBlk 1 214 [.x10] s t /\ t.getReg .x10=s.getReg .x27+18446744073709551615#64:=by
 refine ⟨_,⟨symRun_safe_reloc uU rfl (CodeAt.sub codeAt_ms_search 213 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uU.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uU.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bH (s:MachineState) (hpc:s.pc=ad MB 169) :
    ∃ t,LzBlk 3 (if ¬ (s.getReg .x8 <<< ((1#64:Word).toNat % 64)).toNat < (s.getReg .x23).toNat then 173 else 172) [.x5,.x31] s t /\
     t.getReg .x31=0#64:=by
 refine ⟨_,⟨symRun_safe_reloc uH rfl (CodeAt.sub codeAt_ms_search 169 3 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uH.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cV _ _) rfl rfl
 · simp only [SGR,uH.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bH2 (s:MachineState) (hpc:s.pc=ad MB 172) (hv:safeAccessValid (s.getReg .x9+88#64) 8=true) :
    ∃ t,LzBlk 1 173 [.x31] s t /\ t.getReg .x31=s.getMem (s.getReg .x9+88#64):=by
 refine ⟨_,⟨symRun_safe_reloc uH2 rfl (CodeAt.sub codeAt_ms_search 172 1 (by dc)) s hpc (by
  simp only [Result.obligsSafe,uH2.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uH2.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uH2.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bI (s:MachineState) (hpc:s.pc=ad MB 173):∃ t,LzBlk 1 174 [.x5] s t /\ t.getReg .x5=s.getReg .x10:=by
 refine ⟨_,⟨symRun_safe_reloc uI rfl (CodeAt.sub codeAt_ms_search 173 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uI.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uI.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bJ (s:MachineState) (hpc:s.pc=ad MB 175) :
    ∃ t,LzBlk 2 177 [.x28] s t /\ t.getReg .x28=s.getReg .x8 <<< ((1#64:Word).toNat % 64)+1#64:=by
 refine ⟨_,⟨symRun_safe_reloc uJ rfl (CodeAt.sub codeAt_ms_search 175 2 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uJ.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uJ.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bK (s:MachineState) (hpc:s.pc=ad MB 178) (v1:safeAccessValid (s.getReg .x2+112#64) 8=true)
    (v2:(s.getReg .x5+s.getReg .x30).toNat % 8=0) (v3:safeAccessValid (s.getReg .x5+s.getReg .x30) 4=true) :
    ∃ t,SafeSteps s54KgImage s 3 3 t /\ t.pc=ad MB 181 /\ RegsPreserved [.x5] s t /\
     ∀ a,t.getMem a=if a=s.getReg .x2+112#64 then (UnOp.ld LoadKind.wu 0).eval (s.getMem (s.getReg .x5+s.getReg .x30))
      else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc uK rfl (CodeAt.sub codeAt_ms_search 178 3 (by dc)) s hpc ?_,?_,
  SymState.regsPreserved rfl s _,fun a => ?_⟩
 · simp only [Result.obligsSafe,uK.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval,BVZ]
   exact ⟨v1,v2,v3⟩
 · rw [SPC];dsimp only [uK.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGM,uK.res,memEval,Addr.eval,E.eval,BinOp.eval,BVZ]
   by_cases h:a=s.getReg .x2+112#64 <;> simp [h]
theorem ju_bY (s:MachineState) (hpc:s.pc=ad MB 181) (hv:safeAccessValid (s.getReg .x2+112#64) 8=true) :
    ∃ t,LzBlk 2 (if s.getMem (s.getReg .x2+112#64)=0#64 then 209 else 183) [.x7] s t /\
     t.getReg .x7=s.getMem (s.getReg .x2+112#64):=by
 refine ⟨_,⟨symRun_safe_reloc uY rfl (CodeAt.sub codeAt_ms_search 181 2 (by dc)) s hpc (by
  simp only [Result.obligsSafe,uY.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uY.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
 · simp only [SGR,uY.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bY2 (s:MachineState) (hpc:s.pc=ad MB 184) :
    ∃ t,LzBlk 1 (if s.getReg .x26=s.getReg .x5 then 209 else 185) [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc uY2 rfl (CodeAt.sub codeAt_ms_search 184 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [uY2.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
theorem ju_bT (s:MachineState) (hpc:s.pc=ad MB 212) :
    ∃ t,LzBlk 1 (if s.getReg .x26=s.getReg .x5 then 217 else 213) [] s t:=by
 refine ⟨_,⟨symRun_safe_reloc uT rfl (CodeAt.sub codeAt_ms_search 212 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩⟩
 rw [SPC];dsimp only [uT.res,E.eval,BinOp.eval,CmpOp.eval];exact pcT (cE _ _) rfl rfl
theorem ju_bM (s:MachineState) (hpc:s.pc=ad MB 185) (hv:safeAccessValid (s.getReg .x2+128#64) 8=true) :
    ∃ t,SafeSteps s54KgImage s 5 5 t /\ t.pc=ad MB 190 /\ RegsPreserved [.x6,.x10,.x11] s t /\
     t.getReg .x10=s.getReg .x27+18446744073709551615#64 /\ t.getReg .x11=s.getReg .x7+18446744073709551615#64 /\
     ∀ a,t.getMem a=if a=s.getReg .x2+128#64 then
      (s.getReg .x27+18446744073709551615#64) ||| (s.getReg .x7+18446744073709551615#64) <<< ((16#64:Word).toNat % 64)
      else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc uM rfl (CodeAt.sub codeAt_ms_search 185 5 (by dc)) s hpc ?_,?_,
  SymState.regsPreserved rfl s _,?_,?_,fun a => ?_⟩
 · simp only [Result.obligsSafe,uM.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv
 · rw [SPC];dsimp only [uM.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uM.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGR,uM.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGM,uM.res,memEval,Addr.eval,E.eval,BinOp.eval]
   by_cases h:a=s.getReg .x2+128#64 <;> simp [h]
theorem ju_bM2 (s:MachineState) (hpc:s.pc=ad MB 190)
    (hv:safeAccessValid (s.getReg .x11 <<< ((3#64:Word).toNat % 64)+1196032#64) 8=true) :
    ∃ t,LzBlk 4 194 [.x5,.x6] s t /\ t.getReg .x5=s.getMem (s.getReg .x11 <<< ((3#64:Word).toNat % 64)+1196032#64):=by
 refine ⟨_,⟨symRun_safe_reloc uM2 rfl (CodeAt.sub codeAt_ms_search 190 4 (by dc)) s hpc (by
  simp only [Result.obligsSafe,uM2.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uM2.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uM2.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bN (s:MachineState) (hpc:s.pc=ad MB 195) (v1:safeAccessValid (s.getReg .x2+112#64) 8=true)
    (v2:(s.getReg .x11).toNat % 8=0) (v3:safeAccessValid (s.getReg .x11+22#64) 2=true) :
    ∃ t,SafeSteps s54KgImage s 4 4 t /\ t.pc=ad MB (if s.getReg .x5=0#64 then 199 else 203) /\ RegsPreserved [.x6] s t /\
     t.getReg .x6=s.getReg .x5+18446744073709551615#64 /\
     ∀ a,t.getMem a=if a=s.getReg .x2+112#64 then (UnOp.ld LoadKind.hu 6).eval (s.getMem (s.getReg .x11+16#64))
      else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc uN rfl (CodeAt.sub codeAt_ms_search 195 4 (by dc)) s hpc ?_,?_,
  SymState.regsPreserved rfl s _,?_,fun a => ?_⟩
 · simp only [Result.obligsSafe,uN.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval]
   exact ⟨v1,v2,v3⟩
 · rw [SPC];dsimp only [uN.res,E.eval,BinOp.eval,CmpOp.eval];exact pcF (cN _ _) rfl rfl
 · simp only [SGR,uN.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGM,uN.res,memEval,Addr.eval,E.eval,BinOp.eval]
   by_cases h:a=s.getReg .x2+112#64 <;> simp [h]
theorem ju_bP (s:MachineState) (hpc:s.pc=ad MB 200) (hv:safeAccessValid (s.getReg .x2+128#64) 8=true) :
    ∃ t,LzBlk 1 201 [.x12] s t /\ t.getReg .x12=s.getMem (s.getReg .x2+128#64):=by
 refine ⟨_,⟨symRun_safe_reloc uP rfl (CodeAt.sub codeAt_ms_search 200 1 (by dc)) s hpc (by
  simp only [Result.obligsSafe,uP.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uP.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uP.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bQ (s:MachineState) (hpc:s.pc=ad MB 202) :
    ∃ t,LzBlk 1 203 [.x6] s t /\ t.getReg .x6=s.getReg .x25+18446744073709551615#64:=by
 refine ⟨_,⟨symRun_safe_reloc uQ rfl (CodeAt.sub codeAt_ms_search 202 1 (by dc)) s hpc (by trivial),?_,
  SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uQ.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uQ.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_bR (s:MachineState) (hpc:s.pc=ad MB 203)
    (hv:safeAccessValid (s.getReg .x26 <<< ((3#64:Word).toNat % 64)+1245184#64) 8=true) :
    ∃ t,SafeSteps s54KgImage s 6 6 t /\ t.pc=ad MB 181 /\ RegsPreserved [.x5,.x7,.x26] s t /\
     t.getReg .x26=s.getReg .x26+1#64 /\
     ∀ a,t.getMem a=if a=s.getReg .x26 <<< ((3#64:Word).toNat % 64)+1245184#64 then s.getReg .x6 else s.getMem a:=by
 refine ⟨_,symRun_safe_reloc uR rfl (CodeAt.sub codeAt_ms_search 203 6 (by dc)) s hpc ?_,?_,
  SymState.regsPreserved rfl s _,?_,fun a => ?_⟩
 · simp only [Result.obligsSafe,uR.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval];exact hv
 · rw [SPC];dsimp only [uR.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uR.res,RegFile.get,E.eval,BinOp.eval]
 · simp only [SGM,uR.res,memEval,Addr.eval,E.eval,BinOp.eval]
   by_cases h:a=s.getReg .x26 <<< ((3#64:Word).toNat % 64)+1245184#64 <;> simp [h]
theorem ju_bV (s:MachineState) (hpc:s.pc=ad MB 215) (v1:(s.getReg .x10).toNat % 8=0)
    (v2:safeAccessValid (s.getReg .x10+22#64) 2=true) :
    ∃ t,LzBlk 2 164 [.x27] s t /\ t.getReg .x27=(UnOp.ld LoadKind.hu 6).eval (s.getMem (s.getReg .x10+16#64)):=by
 refine ⟨_,⟨symRun_safe_reloc uV rfl (CodeAt.sub codeAt_ms_search 215 2 (by dc)) s hpc (by
  simp only [Result.obligsSafe,uV.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval]
  exact ⟨v1,v2⟩),?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩,?_⟩
 · rw [SPC];dsimp only [uV.res,E.eval];exact bv_reloc_off MB _ _ _ rfl
 · simp only [SGR,uV.res,RegFile.get,E.eval,BinOp.eval]
theorem ju_hu0 (w:Word):((UnOp.ld LoadKind.hu 0).eval w).toNat=w.toNat % 2 ^ 16:=by
 show ((extractHalfword w (0 / 2)).zeroExtend 64).toNat=_
 rw [extractHalfword_zeroExtend_toNat];simp
theorem ju_zl:∀ (d k:Nat) (s:MachineState) {n:Nat},k+d+1=n -> n ≤ 6144 -> s.pc=ad MB 138 ->
    s.getReg .x6=W64 (aHL+8*k) -> s.getReg .x5=W64 (aHL+8*n) ->
    ∃ t,SafeSteps s54KgImage s (3*(d+1)) (3*(d+1)) t /\ t.pc=ad MB 141 /\ RegsPreserved [.x6] s t /\
     (∀ j,k ≤ j -> j < n -> t.getMem (W64 (aHL+8*j))=0#64) /\ MemEqOutside [(aHL+8*k,aHL+8*n)] s t
 | d,k,s,n,hn,h6k,hpc,h6,h5 => by
  have hM:MEMORY_BYTES=2 ^ 24:=rfl
  have q1:aHL=0x118000:=rfl
  obtain ⟨t,run,pc,regs,x6,mem⟩:=ju_bZ s hpc (by rw [h6];exact ok_lo (by om) (by simp only [VM_LO];om))
  rw [h6,ad8,h5,tn (by om),tn (by om)] at pc
  rw [h6,ad8] at x6
  rw [h6] at mem
  have keep:∀ x,x < MEMORY_BYTES -> x ≠ aHL+8*k -> t.getMem (W64 x)=s.getMem (W64 x):=fun x hx hne => by
   rw [mem,if_neg (ne' (by om) (by om) hne)]
  have z0:t.getMem (W64 (aHL+8*k))=0#64:=by rw [mem,if_pos rfl]
  cases d with
  | zero =>
   rw [if_neg (by om)] at pc
   refine ⟨t,run,pc,regs,fun j hj hj' => (by
     obtain rfl:j=k:=by om
     exact z0),fun x hx => (mem x).trans ?_⟩
   rw [if_neg]
   rintro rfl
   have:=hx _ List.mem_cons_self
   rw [tn (by om)] at this;dsimp only at this;om
  | succ d =>
   rw [if_pos (by om)] at pc
   obtain ⟨u,run2,pc2,regs2,z2,o2⟩:=ju_zl d (k+1) t (by om) h6k pc
    (by rw [x6];congr 1) ((regs .x5 (by dc)).trans h5)
   refine ⟨u,by rw [show 3*(d+1+1)=3+3*(d+1) by ring];exact run.trans run2,pc2,
    regs.trans regs2 (fun _ h => h) (fun _ h => h),fun j hj hj' => ?_,fun x hx => ?_⟩
   · rcases Nat.eq_or_lt_of_le hj with rfl | hj
     · rw [o2 _ (fun r hr => by
        rw [List.mem_singleton.mp hr,tn (by om)];dsimp only;om),z0]
     · exact z2 j hj hj'
   · have a1:=hx _ List.mem_cons_self
     rw [o2 x (fun r hr => by rw [List.mem_singleton.mp hr];dsimp only at a1 ⊢;om),mem,if_neg]
     rintro rfl;rw [tn (by om)] at a1;dsimp only at a1;om
theorem ju_hl {F:List PEnt} {eb nx:Nat} (e8:eb % 8=0) (e0:0x190000 ≤ eb) (eB:eb+24*F.length ≤ VM_LO)
    (hnx:nx ≤ 6144) (hF:F.length ≤ 11264) (hli:∀ e ∈ F,e.li < nx) :
    ∀ (m:Nat) (s:MachineState),m ≤ F.length -> s.pc=ad MB 149 -> s.getReg .x5=W64 m ->
     s.getReg .x6=W64 (eb+24*m) -> s.getReg .x30=W64 (aHN+8*m) ->
     s.getReg .x31=W64 aHL -> Lws s eb F -> HlI s F nx m ->
     ∃ t,SafeSteps s54KgImage s (11*m+1) (11*m+1) t /\ t.pc=ad MB 160 /\
      RegsPreserved [.x5,.x6,.x28,.x29,.x30] s t /\ HlI t F nx 0 /\
      MemEqOutside [(aHL,aHL+8*nx),(aHN,aHN+8*F.length)] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have q1:aHL=0x118000:=rfl
 have q3:aHN=0x172000:=rfl
 intro m
 induction m with
 | zero =>
  intro s _ hpc r5 _ _ _ _ hI
  obtain ⟨t,h⟩:=ju_bLb s hpc
  rw [r5,if_pos rfl] at h
  refine ⟨t,h.run,h.pc,fun r _ => h.regs r (by simp),fun x hx => ?_,fun a _ => h.mem a⟩
  rw [h.mem];exact (hI x hx).congr fun j _ => h.mem _
 | succ m ih =>
  intro s hm hpc r5 r6 r30 r31 hL hI
  obtain ⟨s1,h1⟩:=ju_bLb s hpc
  rw [r5,if_neg (fun e => by have:=congrArg BitVec.toNat e;rw [tn (by om)] at this;simp at this)] at h1
  obtain ⟨l1,l2,l3⟩:=hL m (by om)
  set x0:=(F.getD m default).li with hx0
  have hx:x0 < nx:=hli _ (by rw [List.getD_eq_getElem _ _ (by om:m < F.length)];exact List.getElem_mem _)
  have a6:s1.getReg .x6+18446744073709551608#64=W64 (eb+24*m+16):=by
   rw [h1.regs .x6 (by dc),r6,show eb+24*(m+1)=eb+24*m+16+8 by ring];exact sub8 _ (by dc)
  have a30:s1.getReg .x30+18446744073709551608#64=W64 (aHN+8*m):=by
   rw [h1.regs .x30 (by dc),r30,show aHN+8*(m+1)=aHN+8*m+8 by ring];exact sub8 _ (by dc)
  have ae:s1.getReg .x31+(UnOp.ld LoadKind.hu 0).eval (s.getMem (W64 (eb+24*m+16))) <<< ((3#64:Word).toNat % 64) =
      W64 (aHL+8*x0):=by
   have hv:(UnOp.ld LoadKind.hu 0).eval (s.getMem (W64 (eb+24*m+16)))=W64 x0:=by
    apply BVE;rw [ju_hu0,tn (by om)];unfold Sr.lw at l1;om
   rw [h1.regs .x31 (by dc),r31,hv,show (3#64:Word).toNat % 64=3 from rfl,shl_nat _ _ 3 (by dc)];norm_num
  obtain ⟨t,run2,pc2,rg2,t5,t6,t30,m2⟩:=ju_bL s1 h1.pc (w:=s.getMem (W64 (eb+24*m+16)))
   (e:=W64 (aHL+8*x0)) (by rw [a6,h1.mem]) ae
   (by rw [a30];exact ok_lo (by om) (by om)) (ok_lo (by om) (by om))
   (by rw [h1.regs .x6 (by dc),r6,tn (by om)];om) (by rw [a6];exact ok_sub_lo (by om) (by om))
  rw [a30,h1.regs .x5 (by dc),r5] at m2
  have nHN:∀ j < F.length,j ≠ m -> t.getMem (W64 (aHN+8*j))=s.getMem (W64 (aHN+8*j)):=fun x h h' => by
   rw [m2,if_neg (ne' (by om) (by om) (by om)),if_neg (ne' (by om) (by om) (by om)),h1.mem]
  have o2:MemEqOutside [(aHL,aHL+8*nx),(aHN,aHN+8*F.length)] s t:=fun a ha => by
   rw [m2,if_neg,if_neg,h1.mem]
   · rintro rfl;have:=ha (aHN,aHN+8*F.length) (by simp);rw [tn (by om)] at this;dsimp only at this;om
   · rintro rfl;have:=ha (aHL,aHL+8*nx) (by simp);rw [tn (by om)] at this;dsimp only at this;om
  obtain ⟨u,run3,pc3,rg3,hu,o3⟩:=ih t (by om) pc2
   (by rw [t5,h1.regs .x5 (by dc),r5];exact sub8 _ (by dc))
   (by rw [t6,h1.regs .x6 (by dc),r6,show eb+24*(m+1)=eb+24*m+24 by ring];exact sub8 _ (by dc))
   (by rw [t30,a30])
   (by rw [rg2 .x31 (by dc),h1.regs .x31 (by dc),r31])
   (fun j hj => by
    have:Sr.lw t eb j=Sr.lw s eb j:=by
     unfold Sr.lw;rw [o2 _ fun r hr => by rw [tn (by om)];simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;rcases hr with rfl | rfl <;> dsimp only <;> om]
    rw [this];exact hL j hj)
   (fun x h => by
    rw [wl_step (by om) x]
    split_ifs with e
    · have e:x=x0:=e.symm
      subst e
      refine ⟨by rw [m2,if_pos rfl,tn (by om)],?_⟩
      rw [m2,if_neg (ne' (by om) (by om) (by om)),if_pos rfl,h1.mem]
      exact (hI _ h).congr fun j hj => nHN j (mem_wl hj).2 (by have:=(mem_wl hj).1;om)
    · rw [m2,if_neg (ne' (by om) (by om) (fun h' => e (by om))),if_neg (ne' (by om) (by om) (by om)),h1.mem]
      refine (hI x h).congr fun j hj => ?_
      have:=mem_wl hj
      have hjm:j ≠ m:=by have:=(mem_wl hj).1;om
      exact nHN j this.2 hjm)
  refine ⟨u,?_,pc3,?_,hu,fun a ha => (o3 a ha).trans (o2 a ha)⟩
  · rw [show 11*(m+1)+1=1+10+(11*m+1) by ring];exact (h1.run.trans run2).trans run3
  · intro r hr
    rw [rg3 r hr,rg2 r hr,h1.regs r (by simp)]
theorem ju_rowk (nds:List (List Node)) {i e:Nat} (h1:1 ≤ i) (he:e < 2) :
    (s54T nds).row (2*i+e)=(s54T nds).row i+64:=by
 show 0xfffd30+64*(2*i+e).log2=0xfffd30+64*i.log2+64
 rw [log2_kid54 h1 he];ring
theorem ju_rowv (nds:List (List Node)) (i:Nat):(s54T nds).row i=0xfffd30+64*i.log2:=rfl
theorem ju_lg (i:Nat) (h1:1 ≤ i) (hi:i < 412):i.log2 < 9:=by
 have:=(Nat.log2_lt (by om)).mpr (show i < 2 ^ 9 by om);om
theorem ju_ub {nds:List (List Node)} {s:MachineState} (hE:SEnv nds s) {i e:Nat} (h1:2 ≤ i) (hi:i < 412) (he:e < 2)
    (hx9:s.getReg .x9=W64 ((s54T nds).row i)) (hx28:s.getReg .x28=W64 (2*i+e)) :
    s.getReg .x28 <<< ((s.getMem (s.getReg .x9+104#64)).toNat % 64)+s.getMem (s.getReg .x9+120#64) =
     W64 ((s54T nds).ub (2*i+e)) /\ OK (s.getReg .x9+104#64) /\ OK (s.getReg .x9+120#64):=by
 have nd:(s54T nds).Nd (2*i+e):=⟨by om,by change _ < 2*412;omega⟩
 have rk:=ju_rowk nds (i:=i) (by om) he
 have lg:=ju_lg i (by om) hi
 have rv:=ju_rowv nds i
 have e104:s.getReg .x9+104#64=W64 ((s54T nds).row (2*i+e)+8*5):=by
  rw [hx9,show (104#64:Word)=W64 104 from rfl,ad8,rk]
 have e120:s.getReg .x9+120#64=W64 ((s54T nds).row (2*i+e)+8*7):=by
  rw [hx9,show (120#64:Word)=W64 120 from rfl,ad8,rk]
 refine ⟨?_,by rw [e104];exact row_ok (by om) (by om) (by om),by rw [e120];exact row_ok (by om) (by om) (by om)⟩
 rw [e104,e120,rowW54 hE (by om) (by om) (by om),rowW54 hE (by om) (by om) (by om),hx28,
  ← (s54_ub_ok nds nd).1,w_ne6 nds (by om)]
 have sh:=(s54_nodeRow (i:=2*i+e) ⟨by om,by omega⟩).1.sh_hi
 unfold s54Sh s54N
 unfold s54N at sh
 rw [NML sh]
abbrev UL:List Reg:=[.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x25,.x26,.x27,.x28,.x29,.x30,.x31]
theorem ju_ru {cl:List Reg} {s t:MachineState} (h:RegsPreserved cl s t) (hc:∀ r ∈ cl,r ∈ UL:=by decide) :
    RegsPreserved UL s t:=h.mono hc
theorem ju_rt {s t u:MachineState} (h:RegsPreserved UL s t) (h':RegsPreserved UL t u):RegsPreserved UL s u :=
 h.trans h' (fun _ h => h) (fun _ h => h)
theorem ju_zero (s:MachineState) {nx:Nat} (hnx:nx ≤ 6144) (hpc:s.pc=ad MB 138)
    (h6:s.getReg .x6=W64 aHL) (h5:s.getReg .x5=W64 (aHL+8*nx)) :
    ∃ t,SafeSteps s54KgImage s (3*max nx 1) (3*max nx 1) t /\ t.pc=ad MB 141 /\ RegsPreserved [.x6] s t /\
     (∀ j,j < nx -> t.getMem (W64 (aHL+8*j))=0#64) /\ MemEqOutside [(aHL,aHL+8*max nx 1)] s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have q1:aHL=0x118000:=rfl
 rcases Nat.eq_zero_or_pos nx with rfl | hp
 · obtain ⟨t,run,pc,regs,-,mem⟩:=ju_bZ s hpc (by rw [h6];exact ok_lo (by om) (by simp only [VM_LO];om))
   rw [h6,ad8,h5,tn (by om),tn (by om),if_neg (by om)] at pc
   refine ⟨t,run,pc,regs,fun j hj => absurd hj (by om),fun a ha => ?_⟩
   rw [mem,h6,if_neg]
   rintro rfl
   have:=ha _ List.mem_cons_self
   rw [tn (by om)] at this;dsimp only at this;om
 · obtain ⟨t,run,pc,regs,z,o⟩:=ju_zl (nx - 1) 0 s (n:=nx) (by om) hnx hpc (by rw [h6]) h5
   rw [show nx - 1+1=max nx 1 by om] at run
   exact ⟨t,run,pc,regs,fun j hj => z j (by om) hj,by rw [show max nx 1=nx by om];simpa using o⟩
set_option maxHeartbeats 4000000 in
theorem ju_pre {nds:List (List Node)} {s:MachineState} {i rd nx u0 u1:Nat} {F:List PEnt}
    (hpc:s.pc=ad MB 131) (hE:SEnv nds s) (h1:2 ≤ i) (hi:i < 412)
    (hA:AtS (s54T nds) s i F.length) (hN:S54NodeL (s54T nds) s i rd F)
    (hcnt:s.getMem (W64 (Tab.sa (2*i)))=W64 nx) (hnx:nx ≤ 6144) (hli:∀ e ∈ F,e.li < nx)
    (hF:F.length ≤ 11264)
    (hub:s.getMem (W64 ((s54T nds).ub (2*i)))=W64 (u0+2 ^ 32*u1)) (hu0:u0 < 2 ^ 32)
    (hu1:u1 < 2 ^ 32) :
    ∃ t n c,n ≤ 3*nx+11*F.length+40 /\ SafeSteps s54KgImage s n c t /\ t.pc=ad MB 164 /\ SEnv nds t /\
     AtS (s54T nds) t i F.length /\ t.getReg .x26=0#64 /\ t.getReg .x27=W64 u0 /\ HlI t F nx 0 /\
     t.getMem (W64 (Tab.sa i+8))=W64 F.length /\ RegsPreserved UL s t /\
     (∀ a,a < MEMORY_BYTES -> ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+16) -> ¬ (aHL ≤ a /\ a < aHL+8*6144) ->
      ¬ (aHN ≤ a /\ a < aHN+8*F.length) -> t.getMem (W64 a)=s.getMem (W64 a)) /\
     MemEqOutside (S54Wr (s54T nds)) s t:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have q1:aHL=0x118000:=rfl
 have q3:aHN=0x172000:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have nd:(s54T nds).Nd i:=⟨h1,by change i < 2*412;omega⟩
 have hsi:=hs i
 have hs2:=hs (2*i)
 have nl:(s54T nds).Nd (2*i):=⟨by om,by change 2*i < 2*412;omega⟩
 obtain ⟨eb1,eb8,eb0,ebB⟩:=s54_eb_ok nds nd
 obtain ⟨-,ub8,ub0,ubB⟩:=s54_ub_ok nds nl
 have rm:=(s54_room_le nds nd).1
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hr:=hN.room
 have rv:=ju_rowv nds i
 have lg:=ju_lg i (by om) hi
 obtain ⟨s1,run1,pc1,rg1,m1⟩:=ju_bA0 s hpc (by rw [hA.2.1,ad8];exact ok_lo (by rw [hs];om) (by rw [hs];om))
 rw [hA.2.1,hA.2.2,ad8] at m1
 have e6:s1.getReg .x22+s1.getReg .x8 <<< ((6#64:Word).toNat % 64)=W64 (Tab.sa (2*i)):=by
  rw [rg1 _ (by simp),rg1 _ (by simp),hE.s6,hA.1.1,show (6#64:Word).toNat % 64=6 from rfl,
   show (0x110000#64:Word)=W64 0x110000 from rfl,shl_nat _ _ 6 (by dc),hs];congr 1;om
 obtain ⟨s2,h2,x5b,x6b⟩:=ju_bA s1 pc1 (by rw [e6];exact ok_lo (by rw [hs];om) (by rw [hs];om))
 rw [e6,m1,if_neg (ne' (x:=Tab.sa (2*i)) (y:=Tab.sa i+8) (by rw [hs];om) (by rw [hs];om) (by rw [hs,hs];om)),hcnt,
  show (3#64:Word).toNat % 64=3 from rfl,BitVec.add_comm,show (1146880#64:Word)=W64 aHL from rfl,
  shl_nat _ _ 3 (by dc)] at x5b
 obtain ⟨s3,run3,pc3,rg3,z3,o3⟩:=ju_zero s2 hnx h2.pc (by rw [x6b]) (by rw [x5b];norm_num)
 have x9:s3.getReg .x9=W64 ((s54T nds).row i):=by
  rw [rg3 _ (by simp),h2.regs _ (by simp),rg1 _ (by simp),hA.1.2]
 have x8:s3.getReg .x8=W64 i:=by
  rw [rg3 _ (by simp),h2.regs _ (by simp),rg1 _ (by simp),hA.1.1]
 obtain ⟨s4,run4,pc4,x13,rg4,m4⟩:=callBase (k:=141) (w:=0x3c0000ef#32) (off:=0x3c0#21) (by dc) (by dc) rfl
  (by dc) s3 pc3 (by rw [x9,rv];exact ok_hi (by om) (by simp only [VM_HI];om) (by om))
  (by rw [x9,ad8,rv];exact ok_hi (by om) (by simp only [VM_HI];om) (by om))
 have fr3:∀ a,a < MEMORY_BYTES -> ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+16) -> ¬ (aHL ≤ a /\ a < aHL+8*6144) ->
     s3.getMem (W64 a)=s.getMem (W64 a):=fun a ha n1 n2 => by
  rw [o3 _ (fun r hr => by rw [List.mem_singleton.mp hr,tn (by om)];dsimp only;om),h2.mem,m1,
   if_neg (ne' (by om) (by rw [hs];om) (fun h => n1 (by rw [h];om)))]
 have E3:SEnv nds s3:=SEnv.frameT hE (fun r hr => by
     rw [rg3 _ (by revert r;dc),h2.regs _ (by revert r;dc),rg1 _ (by simp)])
  (fun a ha h0 h1 => fr3 a ha (by rw [hs];om) (by om))
 rw [x9,x8,ebT E3.tab nd] at x13
 obtain ⟨s5,c5,run5,pc5,rg5,m5,x5c,x6c,x30c,x31c⟩:=ju_bC s4 pc4
 have x25:s4.getReg .x25=W64 F.length:=by
  rw [rg4 _ (by simp),rg3 _ (by simp),h2.regs _ (by simp),rg1 _ (by simp),hA.2.2]
 rw [x25] at x5c x30c
 rw [x13,x25,rg4 _ (by simp),rg3 _ (by simp),h2.regs _ (by simp),rg1 _ (by simp),hE.s2,mul24] at x6c
 rw [show (3#64:Word).toNat % 64=3 from rfl,BitVec.add_comm,show (1515520#64:Word)=W64 aHN from rfl,
  shl_nat _ _ 3 (by dc)] at x30c
 have fr5:∀ a,a < MEMORY_BYTES -> ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+16) -> ¬ (aHL ≤ a /\ a < aHL+8*6144) ->
     s5.getMem (W64 a)=s.getMem (W64 a):=fun a ha n1 n2 => by
  rw [m5,m4];exact fr3 a ha n1 n2
 obtain ⟨s6,run6,pc6,rg6,hl6,o6⟩:=ju_hl (F:=F) (nx:=nx) eb8 eb0 (by om) hnx hF hli F.length s5 le_rfl pc5 x5c
  x6c (by rw [x30c];norm_num) (by rw [x31c])
  (fun j hj => by
   have:Sr.lw s5 ((s54T nds).eb i) j=Sr.lw s ((s54T nds).eb i) j:=by
    unfold Sr.lw;rw [fr5 _ (by om) (by rw [hs];om) (by om)]
   rw [this];exact hN.ents.lws j hj)
  (fun x hx => by
   rw [wl_end,m5,m4,z3 x hx];rfl)
 obtain ⟨s7,h7,x26d,x28d⟩:=ju_bD s6 pc6
 have k6:∀ r,r ∉ UL -> s6.getReg r=s.getReg r:=fun r hr =>
  (ju_rt (ju_rt (ju_rt (ju_rt (ju_rt (ju_ru rg1) (ju_ru h2.regs)) (ju_ru rg3)) (ju_ru rg4)) (ju_ru rg5)) (ju_ru rg6)) r hr
 have x8':s6.getReg .x8=W64 i:=(k6 _ (by dc)).trans hA.1.1
 have x9':s6.getReg .x9=W64 ((s54T nds).row i):=(k6 _ (by dc)).trans hA.1.2
 rw [x8',show (1#64:Word).toNat % 64=1 from rfl,lz_shl1 i (by om)] at x28d
 have fr6:∀ a,a < MEMORY_BYTES -> ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+16) -> ¬ (aHL ≤ a /\ a < aHL+8*6144) ->
     ¬ (aHN ≤ a /\ a < aHN+8*F.length) -> s7.getMem (W64 a)=s.getMem (W64 a):=by
  intro a ha n1 n2 n3
  rw [h7.mem,o6 _ ?_]
  · exact fr5 a ha n1 n2
  · intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> rw [tn (by om)] <;> dsimp only <;> om
 obtain ⟨ub,ok1,ok2⟩:=ju_ub (e:=0) (s:=s7) (nds:=nds)
  (SEnv.frameT hE (fun r hr => by rw [h7.regs _ (by revert r;dc)];exact k6 r (by revert r;dc))
   (fun a ha h0 h1 => fr6 a ha (by rw [hs];om) (by om) (by om)))
  h1 hi (by om) (by rw [h7.regs _ (by dc),x9']) (by rw [x28d,Nat.add_zero])
 obtain ⟨s8,run8,pc8,x5e,rg8,m8⟩:=callHead (k:=162) (w:=0x358000ef#32) (off:=0x358#21) (by dc) (by dc) rfl
  (by dc) s7 h7.pc ok1 ok2
 rw [Nat.add_zero] at ub
 rw [ub] at x5e
 obtain ⟨t,h9,x27e⟩:=ju_bE1 s8 pc8 (by rw [x5e,tn (by om)];exact ub8)
  (by rw [x5e];exact ok_sub_lo (by om) (by om))
 have frT:∀ a,a < MEMORY_BYTES -> ¬ (Tab.sa i+8 ≤ a /\ a < Tab.sa i+16) -> ¬ (aHL ≤ a /\ a < aHL+8*6144) ->
     ¬ (aHN ≤ a /\ a < aHN+8*F.length) -> t.getMem (W64 a)=s.getMem (W64 a):=fun a ha n1 n2 n3 => by
  rw [h9.mem,m8];exact fr6 a ha n1 n2 n3
 have kT:RegsPreserved UL s t :=
  ju_rt (ju_rt (ju_rt (fun r hr => k6 r hr) (ju_ru h7.regs)) (ju_ru rg8)) (ju_ru h9.regs)
 rw [x5e,m8,fr6 _ (by om) (by rw [hs];om) (by om) (by om),hub,wu_lo hu0 hu1] at x27e
 · refine ⟨t,1+6+3*max nx 1+6+7+(11*F.length+1)+2+6+1,_,by om,
    ((((((((run1.trans h2.run).trans run3).trans run4).trans run5).trans run6).trans h7.run).trans run8).trans h9.run),
    h9.pc,?_,⟨⟨(kT _ (by dc)).trans hA.1.1,(kT _ (by dc)).trans hA.1.2⟩,(kT _ (by dc)).trans hA.2.1,?_⟩,
    ?_,x27e,?_,?_,kT,frT,?_⟩
   · exact SEnv.frameT hE (fun r hr => kT r (by revert r;dc)) (fun a ha h0 h1 => frT a ha (by rw [hs];om) (by om) (by om))
   · rw [h9.regs _ (by dc),rg8 _ (by dc),h7.regs _ (by dc),rg6 _ (by dc),rg5 _ (by dc)];exact x25
   · rw [h9.regs _ (by dc),rg8 _ (by dc)];exact x26d
   · intro x hx
     rw [h9.mem,m8,h7.mem];exact (hl6 x hx).congr fun j _ => by rw [h9.mem,m8,h7.mem]
   · rw [h9.mem,m8,h7.mem,o6 _ ?_,m5,m4,o3 _ ?_,h2.mem,m1,if_pos rfl]
     · intro r hr;rw [List.mem_singleton.mp hr,tn (by om)];dsimp only;rw [hs];om
     · intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
       rcases hr with rfl | rfl <;> rw [tn (by om)] <;> dsimp only <;> rw [hs] <;> om
   · intro a ha
     have a2:=ha (0x110000,S54_TAB_HI) (by simp)
     dsimp only at a2
     rw [show S54_TAB_HI=0xddf000 from rfl] at a2
     have mx:max nx 1 ≤ 6144:=by om
     have g1:∀ rng ∈ [(aHL,aHL+8*nx),(aHN,aHN+8*F.length)],a.toNat < rng.1 \/ rng.2 ≤ a.toNat:=by
      intro r hr;simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> dsimp only <;> om
     have g2:∀ rng ∈ [(aHL,aHL+8*max nx 1)],a.toNat < rng.1 \/ rng.2 ≤ a.toNat:=by
      intro r hr;rw [List.mem_singleton.mp hr];dsimp only;om
     have g3:¬ a=W64 (Tab.sa i+8):=by
      rintro rfl;rw [tn (by rw [hs];om),hs] at a2;om
     rw [h9.mem,m8,h7.mem,o6 _ g1,m5,m4,o3 _ g2,h2.mem,m1,if_neg g3]
theorem ju_cap {nds:List (List Node)} {k:Nat} (hk:k < 279) {w:BitVec 32} {off:BitVec 21}
    (hw:(CODE_ms_search.drop k).take 1=[w]) (hd:decodeInstruction w=some (.base (.JAL .x1 off)))
    (ht:ad MB k+signExtend21 off=S54_PC_ms_fix_cap) {s:MachineState} (hpc:s.pc=ad MB k) (hE:SEnv nds s)
    {i:Nat} (h1:1 ≤ i) (hi:i < 412) (hA:AtN (s54T nds) s i) :
    ∃ t n,n ≤ 5 /\ SafeSteps s54KgImage s n n t /\ t.pc=ad MB (k+1) /\ t.getReg .x5=W64 ((s54T nds).cap i) /\
     RegsPreserved [.x1,.x5] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall hk hw hd ht s hpc
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 have lgi:=ju_lg i h1 hi
 have x9:s1.getReg .x9=W64 ((s54T nds).row i):=(rg1 _ (by dc)).trans hA.2
 obtain ⟨s2,k2,hk2,run2,pc2,x5,rg2,m2⟩:=s54_ms_fix_cap_safe s1 pc1 i (by om) ((rg1 _ (by dc)).trans hA.1)
  ((rg1 _ (by dc)).trans hE.s7) (fun _ => by rw [x9,ad8,rowv];exact ok_hi (by om) (by om) (by om))
 rw [ra1] at pc2
 have w2:s1.getMem (s1.getReg .x9+16#64)=s54W i.log2 2:=by
  rw [x9,show (16#64:Word)=W64 (8*2) from rfl,ad8,m1,rowW54 hE (by om) (by om) (by om)]
 rw [w2] at x5
 have cv:=jm_capv nds h1 hi
 refine ⟨s2,1+k2,by om,run1.trans run2,pc2,?_,rg1.trans rg2 (by dc) (by dc),fun a => (m2 a).trans (m1 a)⟩
 rw [x5];apply BVE;rw [cv,tnat (by have:=BitVec.isLt (if i < 206 then s54W i.log2 2 else 13#64);om)]
theorem ju_kids {nds:List (List Node)} {k:Nat} (hk:k < 279) {w:BitVec 32} {off:BitVec 21}
    (hw:(CODE_ms_search.drop k).take 1=[w]) (hd:decodeInstruction w=some (.base (.JAL .x1 off)))
    (ht:ad MB k+signExtend21 off=S54_PC_ms_kids) {s:MachineState} (hpc:s.pc=ad MB k) (hE:SEnv nds s)
    {i a b:Nat} (h1:2 ≤ i) (hi:i < 412) (hA:AtN (s54T nds) s i) (r10:s.getReg .x10=W64 a)
    (r11:s.getReg .x11=W64 b) :
    ∃ t,SafeSteps s54KgImage s 12 21 t /\ t.pc=ad MB (k+1) /\
     t.getReg .x10=W64 ((s54T nds).eb (2*i)+24*a) /\
     t.getReg .x11=W64 ((s54T nds).eb (2*i+1)+24*b) /\
     RegsPreserved [.x1,.x6,.x10,.x11,.x28,.x29] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall hk hw hd ht s hpc
 have nl:(s54T nds).Nd (2*i):=⟨by om,by change 2*i < 2*412;omega⟩
 have nr:(s54T nds).Nd (2*i+1):=⟨by om,by change 2*i+1 < 2*412;omega⟩
 obtain ⟨ebl1,-,-,-⟩:=s54_eb_ok nds nl
 obtain ⟨ebr1,-,-,-⟩:=s54_eb_ok nds nr
 have lg:=log2_kid54 (i:=i) (e:=0) (by om) (by om)
 have lg':=log2_kid54 (i:=i) (e:=1) (by om) (by om)
 rw [Nat.add_zero] at lg
 have lgi:=ju_lg i (by om) hi
 rw [lg,w_ne6 nds (by om),w_ne6 nds (by om)] at ebl1
 rw [lg',w_ne6 nds (by om),w_ne6 nds (by om)] at ebr1
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 have rowk:(s54T nds).row (2*i)=(s54T nds).row i+64:=by
  have:=ju_rowk nds (i:=i) (e:=0) (by om) (by om);simpa using this
 have x9:s1.getReg .x9=W64 ((s54T nds).row i):=(rg1 _ (by dc)).trans hA.2
 have x8:s1.getReg .x8=W64 i:=(rg1 _ (by dc)).trans hA.1
 have Wk:∀ j,j < 8 -> s1.getMem (s1.getReg .x9+W64 (64+8*j))=s54W (i.log2+1) j:=fun j hj => by
  rw [x9,ad8,m1,← Nat.add_assoc,← rowk,rowW54 hE (by om) (by om) hj,lg]
 have W0:=Wk 0 (by om)
 have W1:=Wk 1 (by om)
 simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at W0 W1
 have okh:∀ j,j < 10 -> safeAccessValid (s1.getReg .x9+W64 (8*j)) 8=true:=fun j hj => by
  rw [x9,ad8,rowv];exact ok_hi (by om) (by om) (by om)
 obtain ⟨s2,run2,pc2,x10,x11,rg2,m2⟩:=s54_ms_kids_safe s1 pc1 ((rg1 _ (by dc)).trans hE.s2) (okh 8 (by om))
  (okh 9 (by om))
 rw [ra1] at pc2
 refine ⟨s2,run1.trans run2,pc2,?_,?_,rg1.trans rg2 (by dc) (by dc),fun a => (m2 a).trans (m1 a)⟩
 · rw [x10,x8,rg1 .x10 (by dc),r10,lz_shl1 i (by om),show (72#64:Word)=W64 (64+8*1) from rfl,
    show (64#64:Word)=W64 64 from rfl,W1,W0,BitVec.mul_comm,ebl1,← ad8,BitVec.mul_comm,
    ← BitVec.ofNat_mul]
 · rw [x11,x8,rg1 .x11 (by dc),r11,lz_shl1 i (by om),show (72#64:Word)=W64 (64+8*1) from rfl,
    show (64#64:Word)=W64 64 from rfl,W1,W0,← ad8,← ebr1,← ad8 (2*i) 1,BitVec.mul_add,BitVec.mul_one,
    show W64 (24*b)=W64 b*24#64 by rw [Nat.mul_comm,BitVec.ofNat_mul]]
   ac_rfl
theorem ju_mod64:∀ d < 10,2 ^ 64 % mMod 3 d=if mMod 3 d=36 then 16 else 0:=by dc
theorem ju_resB {nds:List (List Node)} {s:MachineState} (hpc:s.pc=ad MB 169) (hE:SEnv nds s) {i:Nat}
    (h1:2 ≤ i) (hi:i < 412) (hA:AtN (s54T nds) s i) {ptr:Nat} {v:Node} (r10:s.getReg .x10=W64 ptr)
    (hp8:ptr % 8=0) (hpH:ptr+16 ≤ VM_LO) (hV:Val s ptr v) :
    ∃ t n c,n ≤ 22 /\ SafeSteps s54KgImage s n c t /\ t.pc=ad MB 175 /\
     t.getReg .x30=W64 (8*(v.toNat % (s54T nds).bt (2*i+1))) /\
     RegsPreserved [.x5,.x6,.x7,.x28,.x29,.x30,.x31] s t /\ ∀ a,t.getMem a=s.getMem a:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have nr:(s54T nds).Nd (2*i+1):=⟨by om,by change 2*i+1 < 2*412;omega⟩
 obtain ⟨m1,-,-,m20,mw⟩:=s54_mod_ok nds nr
 have bt:(s54T nds).bt (2*i+1)=s54Mod (2*i+1):=rfl
 rw [bt]
 set m:=s54Mod (2*i+1) with hm
 have lg':=log2_kid54 (i:=i) (e:=1) (by om) (by om)
 have lgi:=ju_lg i (by om) hi
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 have x8:=hA.1
 have x9:=hA.2
 have hk:(if m=36 then 16 else 0) < m:=by split_ifs with h <;> om
 have mm:2*i < 206 -> m=mMod 3 (2*i+1).log2:=fun h => by rw [hm];unfold s54Mod;rw [if_pos (by om)]
 have S2:∃ s2 n,n ≤ 4 /\ SafeSteps s54KgImage s n n s2 /\ s2.pc=ad MB 173 /\ RegsPreserved [.x5,.x31] s s2 /\
     (∀ a,s2.getMem a=s.getMem a) /\
     ((s2.getReg .x31=0#64 /\ m=1) \/
      (s2.getReg .x31=W64 (m+(if m=36 then 16 else 0)*2 ^ 32) /\ (if m=36 then 16 else 0)=2 ^ 64 % m)):=by
  obtain ⟨s1,h1b,x31a⟩:=ju_bH s hpc
  rw [x8,show (1#64:Word).toNat % 64=1 from rfl,lz_shl1 i (by om),hE.s7,tnat (by om),
   show (206#64:Word).toNat=206 from rfl] at h1b
  by_cases c:2*i < 206
  · have pc1:=h1b.pc
    rw [if_neg (by om)] at pc1
    have e88:s1.getReg .x9+88#64=W64 ((s54T nds).row (2*i+1)+8*3):=by
     rw [h1b.regs _ (by dc),x9,show (88#64:Word)=W64 88 from rfl,ad8,ju_rowk nds (by om) (by om)]
    obtain ⟨s2,h2b,x31b⟩:=ju_bH2 s1 pc1 (by rw [e88];exact row_ok (by om) (by om) (by om))
    rw [e88,h1b.mem,rowW54 hE (by om) (by om) (by om),← w_ne6 nds (by om),mw (by om)] at x31b
    refine ⟨s2,4,le_rfl,h1b.run.trans h2b.run,h2b.pc,h1b.regs.trans h2b.regs (by dc) (by dc),
     fun a => (h2b.mem a).trans (h1b.mem a),.inr ⟨?_,?_⟩⟩
    · rw [x31b];congr 1;split_ifs <;> ring
    · rw [mm c,ju_mod64 _ (by have:=Nat.log2_lt (n:=2*i+1) (by om) |>.mpr (show 2*i+1 < 2 ^ 10 by om);om),
       ← mm c]
  · have pc1:=h1b.pc
    rw [if_pos (by om)] at pc1
    refine ⟨s1,3,by om,h1b.run,pc1,h1b.regs,h1b.mem,.inl ⟨x31a,?_⟩⟩
    rw [hm];unfold s54Mod;rw [if_neg (by om)]
 obtain ⟨s2,n2,hn2,run2,pc2,rg2,m2,cx⟩:=S2
 obtain ⟨s3,h3,x5c⟩:=ju_bI s2 pc2
 obtain ⟨s4,run4,pc4,-,ra4,rg4,m4⟩:=s54_call_t2_safe (p:=ad MB 174) (w:=0x2f0003ef#32) (off:=0x2f0#21)
  (tgt:=S54_PC_ms_res) (CodeAt.sub codeAt_ms_search 174 1 (by dc)) rfl (by dc) s3 h3.pc
 have M4:∀ a,s4.getMem a=s.getMem a:=fun a => by rw [m4,h3.mem,m2]
 obtain ⟨s5,n5,c5,hn5,-,run5,pc5,x30,rg5,m5⟩:=s54_ms_res_safe s4 pc4 ptr m (if m=36 then 16 else 0) v m1 m20 hk hp8 hpH
  (by rw [rg4 _ (by dc),x5c,rg2 _ (by dc),r10])
  (by rw [rg4 _ (by dc),h3.regs _ (by dc)];rcases cx with ⟨c1,-⟩ | ⟨c1,-⟩
      · exact .inl c1
      · exact .inr c1)
  (by rw [rg4 _ (by dc),h3.regs _ (by dc)];rcases cx with ⟨-,c2⟩ | ⟨c1,-⟩
      · exact fun _ => c2
      · intro h;rw [c1] at h
        have:=congrArg BitVec.toNat h
        rw [tnat (by split_ifs <;> om)] at this;simp at this;om)
  (by rw [rg4 _ (by dc),h3.regs _ (by dc)];rcases cx with ⟨c1,-⟩ | ⟨-,c2⟩
      · exact fun h => absurd c1 h
      · exact fun _ => c2)
  (by rw [M4];exact hV.1) (by rw [M4];exact hV.2.1) hV.2.2
 rw [ra4] at pc5
 refine ⟨s5,n2+1+1+n5,_,by om,((run2.trans h3.run).trans run4).trans run5,?_,x30,?_,fun a => (m5 a).trans (M4 a)⟩
 · rw [pc5];unfold ad;rw [BitVec.add_assoc,ad8]
 · have L:=[Reg.x5,.x6,.x7,.x28,.x29,.x30,.x31]
   exact (((rg2.trans (c:=[.x5,.x6,.x7,.x28,.x29,.x30,.x31]) h3.regs (by dc) (by dc)).trans
    (c:=[.x5,.x6,.x7,.x28,.x29,.x30,.x31]) rg4 (fun _ h => h) (by dc)).trans
    (c:=[.x5,.x6,.x7,.x28,.x29,.x30,.x31]) rg5 (fun _ h => h) (by dc))
theorem ju_lk {s:MachineState} {eb:Nat}:∀ {l:List Nat} {h:Nat},(∀ j ∈ l,j < 11264) -> Lk s h l -> h=hd1 l /\ MarkChain s eb l
 | [],h,_,hl => ⟨hl,trivial⟩
 | j :: l,h,hb,⟨e,hl⟩ => by
  obtain ⟨e',c⟩:=ju_lk (fun k hk => hb k (List.mem_cons_of_mem _ hk)) hl
  refine ⟨e,?_,c⟩
  apply BVE
  rw [tnat (by rw [← e'];exact BitVec.isLt _)];exact e'
theorem ju_mc {s t:MachineState} {eb:Nat} (hm:∀ a,t.getMem a=s.getMem a):∀ {l:List Nat},MarkChain s eb l -> MarkChain t eb l
 | [],_ => trivial
 | _ :: _,⟨e,c⟩ => ⟨(hm _).trans e,ju_mc hm c⟩
theorem ju_and (n a:Nat) (ha:a=0 \/ a=1) :
    W64 n &&& (0#64 - W64 a)=if a=1 then W64 n else 0#64:=by
 rcases ha with rfl | rfl
 · simp
 · rw [if_pos rfl,show (0#64 - W64 1:Word)=BitVec.allOnes 64 by dc,BitVec.and_allOnes]
theorem ju_mark {nds:List (List Node)} {k:Nat} (hk:k < 279) {w:BitVec 32} {off:BitVec 21}
    (hw:(CODE_ms_search.drop k).take 1=[w]) (hd:decodeInstruction w=some (.base (.JAL .x1 off)))
    (ht:ad MB k+signExtend21 off=S54_PC_ms_mark) {s:MachineState} (hpc:s.pc=ad MB k) (hE:SEnv nds s)
    {i x nx a4:Nat} {F:List PEnt} {g:Nat -> Nat} (h1:2 ≤ i) (hi:i < 412) (hA:AtN (s54T nds) s i)
    (r27:s.getReg .x27=W64 (x+1)) (r14:s.getReg .x14=W64 a4) (ha4:a4=0 \/ a4=1)
    (hx:x < nx) (hnx:nx ≤ 6144) (hH:HlI s F nx 0) (hL:Lws s ((s54T nds).eb i) F) (hF:F.length ≤ 11264)
    (hR:F.length ≤ (s54T nds).room i) (hn:(F.map ixs).Nodup) (hri:∀ e ∈ F,e.ri < 6144)
    (hW:Wds s aMK 6144 g) (hg:∀ y < 6144,mark F x y=0 -> g y=0) :
    ∃ t n c,n ≤ 14*(withL F x).length+17 /\ SafeSteps s54KgImage s n c t /\ t.pc=ad MB (k+1) /\
     RegsPreserved [.x1,.x5,.x6,.x7,.x13,.x14,.x28,.x29,.x31] s t /\
     MemEqOutside [(0xfffca0+120,0xfffca0+128),(0x124000,0x130000)] s t /\
     Wds t aMK 6144 (fun y => if a4=1 then mark F x y else 0):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have q1:aMK=0x124000:=rfl
 have nd:(s54T nds).Nd i:=⟨h1,by change i < 2*412;omega⟩
 obtain ⟨-,eb8,eb0,ebB⟩:=s54_eb_ok nds nd
 have rm:=(s54_room_le nds nd).1
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 have lgi:=ju_lg i (by om) hi
 obtain ⟨s1,run1,pc1,ra1,rg1,m1⟩:=bcall hk hw hd ht s hpc
 have x9:s1.getReg .x9=W64 ((s54T nds).row i):=(rg1 _ (by dc)).trans hA.2
 have x2:s1.getReg .x2=W64 0xfffca0:=(rg1 _ (by dc)).trans hE.sp
 have a120:s1.getReg .x2+120#64=W64 (0xfffca0+120):=by rw [x2];rfl
 have hwl:∀ j ∈ withL F x,j < F.length /\ (F.getD j default).li=x:=fun j hj => mem_withL.1 hj
 have rdv:∀ j < F.length,(s1.getMem (W64 ((s54T nds).eb i+24*j+16))).toNat / 2 ^ 16 % 2 ^ 16 =
     (F.getD j default).ri:=fun j hj => by
  rw [m1];have:=hL j hj;unfold Sr.lw at this;om
 have hlk:=ju_lk (eb:=(s54T nds).eb i) (fun j hj => by have:=(hwl j hj).1;om) (by have:=hH x hx;rwa [wl_zero] at this)
 obtain ⟨t,n,c,hn',-,run2,pc2,rg2,o2,hset,hkeep⟩:=s54_ms_mark_safe s1 pc1 ((s54T nds).eb i) F.length (x+1)
  (withL F x) (W64 a4) eb8 eb0 (by om) (by om) (by om) (by om)
  (by rw [a120];exact ok_hi (by om) (by om) (by om)) (by rw [a120,tn (by om)];om)
  (by rw [x9,rowv];exact ok_hi (by om) (by om) (by om))
  (by rw [x9,ad8,rowv];exact ok_hi (by om) (by om) (by om))
  (by rw [x9,a120,rowv];exact ne' (by om) (by om) (by om))
  (by rw [x9,a120,ad8,rowv];exact ne' (by om) (by om) (by om))
  (by rw [x9,(rg1 _ (by dc)).trans hA.1,ebT (by intro k hk;rw [m1];exact hE.tab k hk) nd])
  ((rg1 _ (by dc)).trans hE.s2) ((rg1 _ (by dc)).trans r27) ((rg1 _ (by dc)).trans r14)
  (by rw [m1,Nat.add_sub_cancel];exact BVE (by rw [tnat (by rw [← hlk.1];exact BitVec.isLt _)];exact hlk.1))
  (fun e he => (hwl e he).1) (List.Nodup.filter _ List.nodup_range)
  (fun e he => by rw [rdv e (hwl e he).1];exact hri _ (by rw [List.getD_eq_getElem _ _ (hwl e he).1];exact List.getElem_mem _))
  (ju_mc m1 hlk.2)
 have uq:∀ e ∈ withL F x,∀ e' ∈ withL F x,(F.getD e' default).ri=(F.getD e default).ri -> e'=e:=fun e he e' he' h => by
  obtain ⟨l1,l2⟩:=hwl e he
  obtain ⟨l1',l2'⟩:=hwl e' he'
  rw [List.getD_eq_getElem _ _ l1] at l2 h
  rw [List.getD_eq_getElem _ _ l1'] at l2' h
  have:(F.map ixs)[e']'(by simp;om)=(F.map ixs)[e]'(by simp;om):=by simp [ixs,l2,l2',h]
  exact (hn.getElem_inj_iff).1 this
 refine ⟨t,1+n,1+c,by om,run1.trans run2,by rw [pc2,ra1],?_,fun a ha => ?_,fun y hy => ?_⟩
 · exact rg1.trans rg2 (by dc) (by dc)
 · rw [o2 a ?_,m1]
   intro r hr;apply ha;rw [a120,tn (by om)] at hr;exact hr
 · by_cases ex:∃ e ∈ withL F x,(F.getD e default).ri=y
   · obtain ⟨e,he,hy'⟩:=ex
     have:=hset e he (fun e' he' hne => by rw [rdv e' (hwl e' he').1,rdv e (hwl e he).1];exact fun h => hne (uq e he e' he' h))
     rw [rdv e (hwl e he).1,hy',ju_and _ _ ha4] at this
     rw [this]
     have mk:mark F x y=e+1:=by
      have:=mark_of_mem hn (hwl e he).1;rwa [(hwl e he).2,hy'] at this
     split_ifs <;> simp [mk]
   · push Not at ex
     have mz:=mark_zero ex
     rw [hkeep y hy (fun e he => by rw [rdv e (hwl e he).1];exact ex e he),m1,hW y hy,hg y hy mz]
     dsimp only;rw [mz];split_ifs <;> rfl
structure UK (nds:List (List Node)) (i:Nat) (l r:PSt) (F:List PEnt) (ur:List Nat) (sR:MachineState):Prop where
 i2:2 ≤ i
 i4:i < 412
 el:EntsAt sR ((s54T nds).eb (2*i)) l.es
 er:EntsAt sR ((s54T nds).eb (2*i+1)) r.es
 rl:l.es.length ≤ (s54T nds).room (2*i)
 rr:r.es.length ≤ (s54T nds).room (2*i+1)
 bk:S54Bkts 48 sR ((s54T nds).ub (2*i+1)) ((s54T nds).eb (2*i+1)) ((s54T nds).bt (2*i+1)) r.es ur
 urr:∀ y ∈ ur,y < r.es.length
 urn:ur.Nodup
 fli:∀ e ∈ F,e.li < l.es.length
 fri:∀ e ∈ F,e.ri < r.es.length
 fnd:(F.map ixs).Nodup
 fc:F.length ≤ (s54T nds).cap i
structure UV (nds:List (List Node)) (i rd:Nat) (F:List PEnt) (nx:Nat) (sR t:MachineState) (es:List PEnt)
    (out:List Nat):Prop where
 env:SEnv nds t
 at_:AtS (s54T nds) t i es.length
 node:S54NodeL (s54T nds) t i rd es
 full:t.getMem (W64 (Tab.sa i+8))=W64 F.length
 arr:Arr t aES out
 s10:t.getReg .x26=W64 out.length
 hl:HlI t F nx 0
 fr:∀ a,a < MEMORY_BYTES -> ¬ Scr (s54T nds) a -> ¬ (0x118000 ≤ a /\ a < 0x190000) -> ¬ S54Own (s54T nds) i a ->
  t.getMem (W64 a)=sR.getMem (W64 a)
 regs:RegsPreserved UL sR t
 nxb:nx ≤ 6144
 fb:F.length ≤ 11264
 ob:out.length ≤ 11264
 wr:MemEqOutside (S54Wr (s54T nds)) sR t
theorem wr_rng {nds:List (List Node)} {rs:List (Nat × Nat)} {s t:MachineState} (h:MemEqOutside rs s t)
    (hr:∀ r ∈ rs,(0x1000 ≤ r.1 /\ r.2 ≤ 0x1060) \/ (0x110000 ≤ r.1 /\ r.2 ≤ 0xddf000) \/
     (0xfffca0+112 ≤ r.1 /\ r.2 ≤ 0xfffca0+144)) :
    MemEqOutside (S54Wr (s54T nds)) s t:=fun a ha => h a fun r hr' => by
 have a1:=ha (0x1000,0x1060) (by simp [S54Wr])
 have a2:=ha (0x110000,S54_TAB_HI) (by simp [S54Wr])
 have a3:=ha ((s54T nds).F+112,(s54T nds).F+144) (by simp [S54Wr])
 have hF:(s54T nds).F=0xfffca0:=rfl
 rw [hF] at a3
 rw [show S54_TAB_HI=0xddf000 from rfl] at a2
 dsimp only at a1 a2 a3
 have:=hr r hr'
 om
theorem wr_if {nds:List (List Node)} {s t:MachineState} {v:Nat} {w:Word}
    (hv:(0x1000 ≤ v /\ v+8 ≤ 0x1060) \/ (0x110000 ≤ v /\ v+8 ≤ 0xddf000) \/ (0xfffca0+112 ≤ v /\ v+8 ≤ 0xfffca0+144))
    (h:∀ a,t.getMem a=if a=W64 v then w else s.getMem a):MemEqOutside (S54Wr (s54T nds)) s t :=
 wr_rng (rs:=[(v,v+8)]) (fun a ha => by
     rw [h,if_neg];rintro rfl;have:=ha _ List.mem_cons_self
     rw [tn (by simp only [MEMORY_BYTES];om)] at this;dsimp only at this;om)
  (fun r hr => by rw [List.mem_singleton.mp hr];dsimp only;om)
theorem ju_scrF (nds:List (List Node)) {a:Nat} (h:0xfffca0+112 ≤ a /\ a < 0xfffca0+144):Scr (s54T nds) a:=by
 unfold Scr;right;show S54_SP_F+112 ≤ a /\ a < S54_SP_F+144;simp only [S54_SP_F,KG_SP69];om
theorem UV.nop {nds:List (List Node)} {i rd nx:Nat} {F:List PEnt} {sR t t':MachineState} {es:List PEnt}
    {out:List Nat} (h:UV nds i rd F nx sR t es out) (hi:2 ≤ i) (hi':i < 412) (hr:RegsPreserved UL t t')
    (h25:t'.getReg .x25=t.getReg .x25) (h26:t'.getReg .x26=t.getReg .x26)
    (hm:∀ a,a < MEMORY_BYTES -> ¬ Scr (s54T nds) a -> t'.getMem (W64 a)=t.getMem (W64 a))
    (z1:t'.getMem 0x1008#64=0#64) (z2:t'.getMem 0x1030#64=0#64) (z3:t'.getMem 0x1038#64=0#64)
    (hw:MemEqOutside (S54Wr (s54T nds)) t t') :
    UV nds i rd F nx sR t' es out:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have nd:(s54T nds).Nd i:=⟨hi,by change i < 2*412;omega⟩
 have hF:(s54T nds).F=0xfffca0:=rfl
 have nS:∀ a,a < 0x1000 \/ (0x1060 ≤ a /\ a < 0xfffca0+112) \/ 0xfffca0+144 ≤ a -> ¬ Scr (s54T nds) a:=fun a ha hs => by
  unfold Scr at hs;rw [hF] at hs;om
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 refine ⟨SEnv.frameN h.env (fun r hr' => hr r (by revert r hr';dc)) (fun a ha h0 => hm a ha (nS a (by om))) z1 z2 z3,
  ⟨⟨(hr _ (by dc)).trans h.at_.1.1,(hr _ (by dc)).trans h.at_.1.2⟩,(hr _ (by dc)).trans h.at_.2.1,
   h25.trans h.at_.2.2⟩,
  S54NodeL.frameZ nd (fun a ha => hm a (s54Own_scr nds (by om) ha).2 (s54Own_scr nds (by om) ha).1) h.node,
  (hm _ (by rw [hs];om) (nS _ (by rw [hs];om))).trans h.full,
  fun j hj => (hm _ (by have:=h.ob;simp only [aES];om) (nS _ (by have:=h.ob;simp only [aES];om))).trans (h.arr j hj),
  h26.trans h.s10,
  fun x hx => by
   have nx:=h.nxb
   rw [hm _ (by simp only [aHL];om) (nS _ (by simp only [aHL];om))]
   exact (h.hl x hx).congr fun j hj => by
    have:=(mem_wl hj).2;have:=h.fb
    exact hm _ (by simp only [aHN];om) (nS _ (by simp only [aHN];om)),
  fun a ha n1 n2 n3 => (hm a ha n1).trans (h.fr a ha n1 n2 n3),
  ju_rt h.regs hr,h.nxb,h.fb,h.ob,h.wr.trans hw⟩
theorem UV.out {nds:List (List Node)} {i rd nx:Nat} {F:List PEnt} {sR t t':MachineState} {es:List PEnt}
    {out:List Nat} {v:Nat} (h:UV nds i rd F nx sR t es out) (hi:2 ≤ i) (hi':i < 412) (hr:RegsPreserved UL t t')
    (h25:t'.getReg .x25=t.getReg .x25) (h26:t'.getReg .x26=W64 (out.length+1))
    (hm:∀ a,t'.getMem a=if a=W64 (aES+8*out.length) then W64 v else t.getMem a)
    (hv:v < 2 ^ 64) (ho:out.length+1 ≤ 11264) :
    UV nds i rd F nx sR t' es (out ++ [v]):=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have nd:(s54T nds).Nd i:=⟨hi,by change i < 2*412;omega⟩
 have q:aES=0x130000:=rfl
 have hF:(s54T nds).F=0xfffca0:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have hk:∀ a,a < MEMORY_BYTES -> a ≠ aES+8*out.length -> t'.getMem (W64 a)=t.getMem (W64 a) :=
  fun a ha hne => by rw [hm,if_neg (ne' (by om) (by om) hne)]
 have nx:=h.nxb
 have fb:=h.fb
 have z:∀ a:Word,a.toNat < 0x2000 -> t'.getMem a=t.getMem a:=fun a ha => by
  rw [hm,if_neg];rintro rfl;rw [tn (by om)] at ha;om
 refine ⟨SEnv.frameN h.env (fun r hr' => hr r (by revert r hr';dc)) (fun a ha h0 => hk a ha (by om))
     (by rw [z _ (by dc)];exact h.env.z8) (by rw [z _ (by dc)];exact h.env.z48) (by rw [z _ (by dc)];exact h.env.z56),
  ⟨⟨(hr _ (by dc)).trans h.at_.1.1,(hr _ (by dc)).trans h.at_.1.2⟩,(hr _ (by dc)).trans h.at_.2.1,
   h25.trans h.at_.2.2⟩,
  S54NodeL.frameZ nd (fun a ha => hk a (s54Own_scr nds (by om) ha).2 (fun e => by
   have:=(s54_own_wrk nds (by om) ha).1;om)) h.node,
  (hk _ (by rw [hs];om) (by rw [hs];om)).trans h.full,
  ?_,by rw [h26,List.length_append,List.length_singleton],
  fun x hx => by
   rw [hk _ (by simp only [aHL];om) (by simp only [aHL];om)]
   exact (h.hl x hx).congr fun j hj => by
    have:=(mem_wl hj).2
    exact hk _ (by simp only [aHN];om) (by simp only [aHN];om),
  fun a ha n1 n2 n3 => (hk a ha (by om)).trans (h.fr a ha n1 n2 n3),
  ju_rt h.regs hr,h.nxb,h.fb,by simp only [List.length_append,List.length_singleton];om,
  h.wr.trans (wr_if (Or.inr (Or.inl ⟨by om,by omega⟩)) hm)⟩
 rw [arr_append]
 refine ⟨fun j hj => (hk _ (by have:=h.ob;om) (by om)).trans (h.arr j hj),?_⟩
 rw [arr_cons]
 exact ⟨by rw [hm,if_pos rfl],Arr.nil _ _⟩
theorem UV.app {nds:List (List Node)} {i rd nx:Nat} {F:List PEnt} {sR t t':MachineState} {es:List PEnt}
    {out:List Nat} {e:PEnt} (h:UV nds i rd F nx sR t es out) (hi:2 ≤ i) (hi':i < 412) (hr:RegsPreserved UL t t')
    (h26:t'.getReg .x26=t.getReg .x26) (hA:AtS (s54T nds) t' i (es.length+1))
    (hN:S54NodeL (s54T nds) t' i rd (es ++ [e]))
    (hm:MemEqOutside [((s54T nds).eb i+24*es.length,(s54T nds).eb i+24*(es.length+1)),(Tab.sa i,Tab.sa i+8)] t t')
    (hlt:es.length < (s54T nds).room i) :
    UV nds i rd F nx sR t' (es ++ [e]) out:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have nd:(s54T nds).Nd i:=⟨hi,by change i < 2*412;omega⟩
 obtain ⟨-,eb8,eb0,ebB⟩:=s54_eb_ok nds nd
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have hk:∀ a,a < MEMORY_BYTES -> ¬ ((s54T nds).eb i ≤ a /\ a < (s54T nds).eb i+24*(es.length+1)) ->
     ¬ (Tab.sa i ≤ a /\ a < Tab.sa i+8) -> t'.getMem (W64 a)=t.getMem (W64 a):=fun a ha n1 n2 =>
  hm _ (fun r hr => by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rw [tn (by om)];rcases hr with rfl | rfl <;> dsimp only <;> om)
 have nx:=h.nxb
 have fb:=h.fb
 have ob:=h.ob
 have rm:=(s54_room_le nds nd).1
 have qE:aES=0x130000:=rfl
 have qL:aHL=0x118000:=rfl
 have qN:aHN=0x172000:=rfl
 have zz:∀ w:Word,w.toNat < 0x2000 -> t'.getMem w=t.getMem w:=fun w hw => hm _ (fun r hr => by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr;rcases hr with rfl | rfl <;> dsimp only <;> (try rw [hs]) <;> om)
 refine ⟨SEnv.frameN h.env (fun r hr' => hr r (by revert r hr';dc)) (fun a ha h0 => hk a ha (by om) (by rw [hs];om))
     ?_ ?_ ?_,by simpa using hA,hN,
  (hk _ (by rw [hs];om) (by rw [hs];om) (by rw [hs];om)).trans h.full,
  fun j hj => (hk _ (by have:=h.ob;om) (by om) (by rw [hs];om)).trans (h.arr j hj),
  h26.trans h.s10,
  fun x hx => by
   rw [hk _ (by om) (by om) (by rw [hs];om)]
   exact (h.hl x hx).congr fun j hj => by
    have:=(mem_wl hj).2
    exact hk _ (by om) (by om) (by rw [hs];om),
  fun a ha n1 n2 n3 => ?_,
  ju_rt h.regs hr,h.nxb,h.fb,h.ob,h.wr.trans (wr_rng hm fun r hr => by
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
   rcases hr with rfl | rfl <;> dsimp only <;> (try rw [hs]) <;> om)⟩
 · rw [zz _ (by dc)];exact h.env.z8
 · rw [zz _ (by dc)];exact h.env.z48
 · rw [zz _ (by dc)];exact h.env.z56
 · refine (hk a ha (fun c => n3 (.inr ⟨nd,.inl ⟨c.1,by omega⟩⟩)) (fun c => n3 (.inl ⟨c.1,by omega⟩))).trans (h.fr a ha n1 n2 n3)
theorem UV.blk {nds:List (List Node)} {i rd nx:Nat} {F:List PEnt} {sR t t':MachineState} {es:List PEnt}
    {out:List Nat} (h:UV nds i rd F nx sR t es out) (hi:2 ≤ i) (hi':i < 412) (hr:RegsPreserved UL t t')
    (h25:t'.getReg .x25=t.getReg .x25) (h26:t'.getReg .x26=t.getReg .x26) (hm:∀ a,t'.getMem a=t.getMem a) :
    UV nds i rd F nx sR t' es out :=
 h.nop hi hi' hr h25 h26 (fun a _ _ => hm _) ((hm _).trans h.env.z8) ((hm _).trans h.env.z48) ((hm _).trans h.env.z56) (fun a _ => hm a)
theorem UV.kid {nds:List (List Node)} {i rd nx:Nat} {F:List PEnt} {sR t:MachineState} {es:List PEnt}
    {out:List Nat} (h:UV nds i rd F nx sR t es out) (hi:2 ≤ i) (hi':i < 412) {j a:Nat}
    (hj:j=2*i \/ j=2*i+1) (ha:S54Own (s54T nds) j a) :
    t.getMem (W64 a)=sR.getMem (W64 a) :=
 h.fr a (s54Own_scr nds (by om) ha).2 (s54Own_scr nds (by om) ha).1
  (fun h' => (s54_own_wrk nds (by om) ha).1 (Or.inl h'))
  (fun h' => absurd (s54T_sep nds j i a (by om) (by om) (by om) (by om) ha h') (by om))
theorem UV.scrw {nds:List (List Node)} {i rd nx:Nat} {F:List PEnt} {sR t t':MachineState} {es:List PEnt}
    {out:List Nat} (h:UV nds i rd F nx sR t es out) (hi:2 ≤ i) (hi':i < 412) (hr:RegsPreserved UL t t')
    (h25:t'.getReg .x25=t.getReg .x25) (h26:t'.getReg .x26=t.getReg .x26) {z:Nat} (hz1:112 ≤ z) (hz2:z+8 ≤ 144)
    {w:Word} (hm:∀ a,t'.getMem a=if a=W64 (0xfffca0+z) then w else t.getMem a) :
    UV nds i rd F nx sR t' es out:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 refine h.nop hi hi' hr h25 h26 (fun a ha hS => ?_) ?_ ?_ ?_ (wr_if (Or.inr (Or.inr ⟨by om,by omega⟩)) hm)
 · rw [hm,if_neg];intro e;apply hS
   have:=congrArg BitVec.toNat e;rw [tn ha.le,tn (by om)] at this;subst this
   exact ju_scrF nds ⟨by om,by omega⟩
 · rw [hm,if_neg (ne' (by om) (by om) (by om))];exact h.env.z8
 · rw [hm,if_neg (ne' (by om) (by om) (by om))];exact h.env.z48
 · rw [hm,if_neg (ne' (by om) (by om) (by om))];exact h.env.z56
theorem ju_hu48 (s:MachineState) (eb y:Nat) :
    (UnOp.ld LoadKind.hu 6).eval (s.getMem (W64 (eb+24*y+16)))=W64 (fld 48 s eb y):=by
 apply BVE
 rw [hu_fld,tnat (by unfold fld;have:=Nat.mod_lt (Sr.lw s eb y / 2 ^ 48) (show 0 < 2 ^ 16 by dc);om)]
 rfl
theorem ju_sh3 (y b:Nat) (hy:y < 2 ^ 20) :
    W64 y <<< ((3#64:Word).toNat % 64)+W64 b=W64 (b+8*y):=by
 rw [BitVec.add_comm,show ((3#64:Word).toNat % 64)=3 from rfl,shl_nat b y 3 (by om)]
 norm_num
theorem ju_spv {nds:List (List Node)} {t:MachineState} (h:SEnv nds t) (z:Nat) :
    t.getReg .x2+W64 z=W64 (0xfffca0+z):=by
 rw [h.sp];exact ad8 _ _
theorem ju_mkL {F:List PEnt} {x y:Nat}:mark F x y ≤ F.length:=by
 unfold mark;split
 · rename_i j hj;have:=(List.findIdx?_eq_some_iff_getElem.1 hj).1;om
 · om
theorem ju_okS (z:Nat) (h1:z % 8=0) (h2:z+8 ≤ 0x360):OK (W64 (0xfffca0+z)) :=
 ok_hi (by om) (by simp only [VM_HI];om) (by simp only [MEMORY_BYTES];om)
set_option maxHeartbeats 4000000 in
theorem ju_y {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {i rd nx k x x0:Nat} {F:List PEnt}
    {l r:PSt} {ur:List Nat} {sR:MachineState} (G:UK nds i l r F ur sR)
    (hq:IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2) (hx:x0 < l.es.length) :
    ∀ (ys:List Nat) {s:MachineState} {es:List PEnt} {out:List Nat} {done:List (Nat × Nat)},
     (∀ y ∈ ys,y < r.es.length) -> s.pc=ad MB 181 -> UV nds i rd F nx sR s es out ->
     s.getReg .x27=W64 (x0+1) -> s.getMem (W64 (0xfffca0+112))=W64 (hd1 ys) ->
     Chain 48 sR ((s54T nds).eb (2*i+1)) ys -> Wds s aMK 6144 (mark F x0) -> out.length ≤ (s54T nds).cap i ->
     UseI F done es out -> (done ++ ys.map fun y => (x0,y)).Nodup ->
     AmtS s (useP c k x l r F ((ys.map fun y => (x0,y)).take ((s54T nds).cap i - out.length)) es out)
      (cE54*min ys.length ((s54T nds).cap i - out.length)+10) fun t y _ m =>
      t.pc=ad MB 209 /\ UV nds i rd F nx sR t y.1 y.2 /\ t.getReg .x27=W64 (x0+1) /\
      Wds t aMK 6144 (mark F x0) /\
      UseI F (done ++ (ys.map fun y => (x0,y)).take ((s54T nds).cap i - out.length)) y.1 y.2 /\
      y.1.length=es.length+m:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have q1:aMK=0x124000:=rfl
 have qE:aES=0x130000:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have i2:=G.i2
 have i4:=G.i4
 have nd:(s54T nds).Nd i:=⟨i2,by change i < 2*412;omega⟩
 have nl:(s54T nds).Nd (2*i):=⟨by om,by change 2*i < 2*412;omega⟩
 have nr:(s54T nds).Nd (2*i+1):=⟨by om,by change 2*i+1 < 2*412;omega⟩
 obtain ⟨-,el8,el0,elB⟩:=s54_eb_ok nds nl
 obtain ⟨-,er8,er0,erB⟩:=s54_eb_ok nds nr
 have rml:=(s54_room_le nds nl).1
 have rmr:=(s54_room_le nds nr).1
 have rmi:(s54T nds).room i=2*(s54T nds).cap i:=if_pos (show i < 412 by om)
 have cpi:=(s54_room_le nds nd).1
 have rl:=G.rl
 have rr:=G.rr
 have rl6:=(s54_room_le nds nl).2.2.1 (by om)
 have rr6:=(s54_room_le nds nr).2.2.1 (by om)
 have fc:=G.fc
 have lgi:=ju_lg i (by om) i4
 have rowv:(s54T nds).row i=0xfffd30+64*i.log2:=rfl
 obtain ⟨kind,layer,w,j1,j2,stp,hhd,hw1,hqq⟩:=hq
 have w0:W64 w=0#64:=hw1.symm.trans rfl
 have pl:∀ k i a,c.finish k i a=pure (merkleNodeOf a,0):=plain
 intro ys
 induction ys with
 | nil =>
  intro s es out done _ hpc hU r27 h112 _ hW hn hI _
  obtain ⟨s1,B1,x7⟩:=ju_bY s hpc (by rw [ju_spv hU.env];exact ju_okS 112 (by om) (by om))
  rw [ju_spv hU.env,h112,if_pos (show W64 (hd1 [])=0#64 from rfl)] at B1
  rw [List.map_nil,List.take_nil,useP,List.append_nil]
  refine (AmtS.steps (k1:=2) (K:=0) B1.run le_rfl (AmtS.pure ?_)).mono (by om) fun _ _ _ _ _ h => h
  exact ⟨B1.pc,hU.blk i2 i4 (ju_ru B1.regs) (B1.regs _ (by dc)) (B1.regs _ (by dc)) B1.mem,
   (B1.regs _ (by dc)).trans r27,fun j hj => (B1.mem _).trans (hW j hj),hI,rfl⟩
 | cons y ys ih =>
  intro s es out done hys hpc hU r27 h112 hC hW hn hI hnd
  have hy:y < r.es.length:=hys y List.mem_cons_self
  have ho:out.length ≤ 11264:=by om
  obtain ⟨s1,B1,x7⟩:=ju_bY s hpc (by rw [ju_spv hU.env];exact ju_okS 112 (by om) (by om))
  have hne:¬ W64 (hd1 (y :: ys))=0#64:=by
   simp only [hd1];intro h;have:=congrArg BitVec.toNat h;rw [tnat (by om)] at this;simp at this
  rw [ju_spv hU.env,h112,if_neg hne] at B1
  rw [ju_spv hU.env,h112] at x7
  have U1:=hU.blk i2 i4 (ju_ru B1.regs) (B1.regs _ (by dc)) (B1.regs _ (by dc)) B1.mem
  obtain ⟨s2,n2,hn2,run2,pc2,x5c,rg2,m2⟩:=ju_cap (k:=183) (w:=0x2bc000ef#32) (off:=700#21) (by dc)
   (by dc) rfl (by dc) B1.pc U1.env (by om) i4 U1.at_.1
  have U2:=U1.blk i2 i4 (ju_ru rg2) (rg2 _ (by dc)) (rg2 _ (by dc)) m2
  obtain ⟨s3,B3⟩:=ju_bY2 s2 pc2
  rw [U2.s10,x5c] at B3
  have U3:=U2.blk i2 i4 (ju_ru B3.regs) (B3.regs _ (by dc)) (B3.regs _ (by dc)) B3.mem
  have r27c:s3.getReg .x27=W64 (x0+1) :=
   (B3.regs _ (by dc)).trans ((rg2 _ (by dc)).trans ((B1.regs _ (by dc)).trans r27))
  have W3:Wds s3 aMK 6144 (mark F x0):=fun j hj => by rw [B3.mem,m2,B1.mem];exact hW j hj
  by_cases full:out.length=(s54T nds).cap i
  · rw [if_pos (by rw [full])] at B3
    rw [show (s54T nds).cap i - out.length=0 by om,List.take_zero,useP,List.append_nil]
    refine (AmtS.steps (k1:=2+n2+1) (K:=0) ((B1.run.trans run2).trans B3.run) (by om)
     (AmtS.pure ?_)).mono (by om) fun _ _ _ _ _ h => h
    exact ⟨B3.pc,U3,r27c,W3,hI,rfl⟩
  rw [if_neg (fun e => full ((ofNat_inj (by om) (by om)).1 e))] at B3
  obtain ⟨d,hd⟩:∃ d,(s54T nds).cap i - out.length=d+1:=⟨(s54T nds).cap i - out.length - 1,by omega⟩
  have hd':(s54T nds).cap i - (out.length+1)=d:=by om
  have x7c:s3.getReg .x7=W64 (y+1):=(B3.regs _ (by dc)).trans ((rg2 _ (by dc)).trans x7)
  obtain ⟨s4,run4,pc4,rg4,x10d,x11d,m4⟩:=ju_bM s3 B3.pc (by rw [ju_spv U3.env];exact ju_okS 128 (by om) (by om))
  rw [r27c,sub1 x0 (by om)] at x10d
  rw [x7c,sub1 y (by om)] at x11d
  rw [r27c,x7c,sub1 x0 (by om),sub1 y (by om),ju_spv U3.env,show ((16#64:Word).toNat % 64)=16 from rfl,
   bv_or_shift_eq_add (by om) (by om) (by om)] at m4
  have U4:=U3.scrw i2 i4 (ju_ru rg4) (rg4 _ (by dc)) (rg4 _ (by dc)) (by om) (by om) m4
  have W4:Wds s4 aMK 6144 (mark F x0):=fun j hj => by
   rw [m4,if_neg (ne' (by om) (by om) (by om))];exact W3 j hj
  have a5:s4.getReg .x11 <<< ((3#64:Word).toNat % 64)+1196032#64=W64 (aMK+8*y):=by
   rw [x11d];exact ju_sh3 y _ (by om)
  obtain ⟨s5,B5,x5m⟩:=ju_bM2 s4 pc4 (by rw [a5];exact ok_lo (by om) (by om))
  rw [a5,W4 y (by om)] at x5m
  have U5:=U4.blk i2 i4 (ju_ru B5.regs) (B5.regs _ (by dc)) (B5.regs _ (by dc)) B5.mem
  obtain ⟨s6,run6,pc6,a10,a11,rg6,m6⟩:=ju_kids (k:=194) (w:=0x300000ef#32) (off:=768#21) (by dc)
   (by dc) rfl (by dc) B5.pc U5.env i2 i4 U5.at_.1 ((B5.regs _ (by dc)).trans x10d)
   ((B5.regs _ (by dc)).trans x11d)
  have U6:=U5.blk i2 i4 (ju_ru rg6) (rg6 _ (by dc)) (rg6 _ (by dc)) m6
  have b16:s6.getReg .x11+16#64=W64 ((s54T nds).eb (2*i+1)+24*y+16):=by
   rw [a11];exact ad8 _ _
  obtain ⟨s7,run7,pc7,rg7,x6m,m7⟩:=ju_bN s6 pc6 (by rw [ju_spv U6.env];exact ju_okS 112 (by om) (by om))
   (by rw [a11,tn (by om)];om) (by rw [a11,ad8];exact ok_sub_lo (by om) (by om))
  have own16:S54Own (s54T nds) (2*i+1) ((s54T nds).eb (2*i+1)+24*y+16) :=
   Or.inr ⟨nr,Or.inl ⟨by om,by omega⟩⟩
  have nxt:(UnOp.ld LoadKind.hu 6).eval (s6.getMem (s6.getReg .x11+16#64))=W64 (hd1 ys):=by
   rw [b16,ju_hu48,← hC.1];unfold fld Sr.lw;rw [U6.kid i2 i4 (Or.inr rfl) own16]
  rw [nxt,ju_spv U6.env] at m7
  have x5k:s6.getReg .x5=W64 (mark F x0 y):=(rg6 _ (by dc)).trans x5m
  rw [x5k] at pc7 x6m
  have U7:=U6.scrw i2 i4 (ju_ru rg7) (rg7 _ (by dc)) (rg7 _ (by dc)) (by om) (by om) m7
  have W7:Wds s7 aMK 6144 (mark F x0):=fun j hj => by
   rw [m7,if_neg (ne' (by om) (by om) (by om)),m6,B5.mem];exact W4 j hj
  have r27g:s7.getReg .x27=W64 (x0+1):=by
   rw [rg7 _ (by dc),rg6 _ (by dc),B5.regs _ (by dc),rg4 _ (by dc),r27c]
  have v112:s7.getMem (W64 (0xfffca0+112))=W64 (hd1 ys):=by rw [m7,if_pos rfl]
  have nd':((done ++ [(x0,y)]) ++ ys.map fun y => (x0,y)).Nodup:=by rw [List.append_assoc];exact hnd
  have mn:min (y :: ys).length ((s54T nds).cap i - out.length)=min ys.length d+1:=by
   rw [List.length_cons,hd];om
  have mk:=ju_mkL (F:=F) (x:=x0) (y:=y)
  rw [mn,hd,List.map_cons,List.take_succ_cons,useP_cons]
  have putO:∀ {t:MachineState} {es':List PEnt} {v:Nat},t.pc=ad MB 203 -> UV nds i rd F nx sR t es' out ->
      t.getReg .x6=W64 v -> v < 2 ^ 64 -> t.getReg .x27=W64 (x0+1) ->
      t.getMem (W64 (0xfffca0+112))=W64 (hd1 ys) -> Wds t aMK 6144 (mark F x0) ->
      ∃ u,SafeSteps s54KgImage t 6 6 u /\ u.pc=ad MB 181 /\ UV nds i rd F nx sR u es' (out ++ [v]) /\
       u.getReg .x27=W64 (x0+1) /\
       u.getMem (W64 (0xfffca0+112))=W64 (hd1 ys) /\ Wds u aMK 6144 (mark F x0):=by
   intro t es' v hp hU' h6 hv h27 h12 hW'
   have aO:t.getReg .x26 <<< ((3#64:Word).toNat % 64)+1245184#64=W64 (aES+8*out.length):=by
    rw [hU'.s10];exact ju_sh3 _ _ (by om)
   obtain ⟨u,runu,pcu,rgu,x26u,mu⟩:=ju_bR t hp (by rw [aO];exact ok_lo (by om) (by om))
   rw [aO,h6] at mu
   rw [hU'.s10] at x26u
   have mo:∀ a,a < MEMORY_BYTES -> a < aES \/ aES+8*11264 ≤ a ->
       u.getMem (W64 a)=t.getMem (W64 a) :=
    fun a hb ha => by
     rw [mu,if_neg];intro e;have:=congrArg BitVec.toNat e
     rw [tn hb.le,tn (by om)] at this;om
   refine ⟨u,runu,pcu,hU'.out i2 i4 (ju_ru rgu) (rgu _ (by dc)) (by rw [x26u];exact add_nat _ _) mu hv (by om),
    (rgu _ (by dc)).trans h27,(mo _ (by om) (by om)).trans h12,
    fun j hj => (mo _ (by om) (by om)).trans (hW' j hj)⟩
  have runA:=(((((B1.run.trans run2).trans B3.run).trans run4).trans B5.run).trans run6).trans run7
  by_cases hm0:mark F x0 y=0
  swap
  ·
   rw [if_neg hm0]
   rw [if_neg (fun e => hm0 ((ofNat_inj (by om) (by om)).1 (e.trans rfl)))] at pc7
   have x6v:s7.getReg .x6=W64 (mark F x0 y - 1):=by
    rw [x6m,← sub1 (mark F x0 y - 1) (by om),Nat.sub_add_cancel (by om)]
   obtain ⟨s8,run8,pc8,U8,r8,h8,W8⟩:=putO pc7 U7 x6v (by om) r27g v112 W7
   have IH:=ih (s:=s8) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) pc8 U8 r8 h8 hC.2 W8
    (by rw [List.length_append,List.length_singleton];om) (hI.known hm0) nd'
   rw [List.length_append,List.length_singleton,hd'] at IH
   refine (AmtS.steps (k1:=2+n2+1+5+4+12+4+6) (K:=cE54*min ys.length d+10) (runA.trans run8)
    (by om) (IH.mono le_rfl ?_)).mono (by simp only [cE54];om) fun _ _ _ _ _ h => h
   rintro t' z k' m' hk' ⟨w1,w2,w3,w4,w5,w6⟩
   exact ⟨w1,w2,w3,w4,by rw [List.append_assoc] at w5;exact w5,w6⟩
  rw [if_pos hm0]
  rw [if_pos (by rw [hm0])] at pc7
  obtain ⟨s8,run8,pc8,ra8,rg8,m8⟩:=bcall (k:=199) (w:=0x318000ef#32) (off:=792#21) (tgt:=S54_PC_ms_hjoin)
   (by dc) (by dc) rfl (by dc) s7 pc7
  have U8:=U7.blk i2 i4 (ju_ru rg8) (rg8 _ (by dc)) (rg8 _ (by dc)) m8
  have E8:=U8.env
  have x10e:s8.getReg .x10=W64 ((s54T nds).eb (2*i)+24*x0):=by
   rw [rg8 _ (by dc),rg7 _ (by dc),a10]
  have x11e:s8.getReg .x11=W64 ((s54T nds).eb (2*i+1)+24*y):=by
   rw [rg8 _ (by dc),rg7 _ (by dc),a11]
  have x8e:s8.getReg .x8=W64 i:=U8.at_.1.1
  have x9e:s8.getReg .x9=W64 ((s54T nds).row i):=U8.at_.1.2
  have EL:=ents_own54 nl rl (fun a ha => U8.kid i2 i4 (Or.inl rfl) ha) G.el
  have ER:=ents_own54 nr rr (fun a ha => U8.kid i2 i4 (Or.inr rfl) ha) G.er
  obtain ⟨⟨L0,L1,LH⟩,-⟩:=EL x0 hx
  obtain ⟨⟨R0,R1,RH⟩,-⟩:=ER y hy
  have sp120:s8.getReg .x2+120#64=W64 (0xfffca0+120):=ju_spv E8 120
  have r48:s8.getReg .x9+48#64=W64 ((s54T nds).row i+8*6):=by rw [x9e];exact ad8 _ _
  have H:=s54_ms_hjoin_safe s8 pc8 kind layer j1 j2 stp (l.at' x0) (r.at' y) E8.gp E8.z8 E8.z48 E8.z56 LH RH
   (by rw [sp120];exact ju_okS 120 (by om) (by om)) (by rw [sp120,tn (by om)];om)
   (by rw [sp120,tn (by om)];om)
   (by rw [x10e];exact ok_lo (by om) (by om)) (by rw [x10e,ad8];exact ok_lo (by om) (by om))
   (by rw [x11e];exact ok_lo (by om) (by om)) (by rw [x11e,ad8];exact ok_lo (by om) (by om))
   (by rw [r48,rowv];exact ok_hi (by om) (by om) (by om))
   (by rw [x10e,sp120];exact ne' (by om) (by om) (by om))
   (by rw [x10e,sp120,ad8];exact ne' (by om) (by om) (by om))
   (by rw [x11e,sp120];exact ne' (by om) (by om) (by om))
   (by rw [x11e,sp120,ad8];exact ne' (by om) (by om) (by om))
   (by rw [r48,sp120,rowv];exact ne' (by om) (by om) (by om))
   (by rw [x10e];exact L0) (by rw [x10e,ad8];exact L1) (by rw [x11e];exact R0) (by rw [x11e,ad8];exact R1)
   (by rw [x8e,r48,rowW54 E8 (by om) (by om) (by om),← lz_w6 nds (by om)];exact hhd)
  dsimp only at H
  have hask:askP c k x l r (x0,y)=hQuery (wireCircuit 1 le_rfl kind layer 0 j1 j2 stp [l.at' x0,r.at' y]) >>=
      fun a => pure (⟨merkleNodeOf a,x0,y,0⟩:PEnt):=by
   simp only [askP,pl,pure_bind,hqq,lz_wc0 w0]
  rw [hask,bind_assoc]
  simp only [pure_bind]
  have H':=AmtS.of_run (k1:=33) (n:=1) (Q:=fun t a _ bl => bl=1 /\ t.pc=ad MB 200 /\
      t.getReg .x10=nodeLo0 (merkleNodeOf a) /\ t.getReg .x11=nodeLo1 (merkleNodeOf a) /\
      t.getMem 0x1008#64=0#64 /\ t.getMem 0x1030#64=0#64 /\ t.getMem 0x1038#64=0#64 /\
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16] s8 t /\
      MemEqOutside [((s8.getReg .x2+120#64).toNat,(s8.getReg .x2+120#64).toNat+8),
       (0x1000,0x1008),(0x1010,0x1030),(0x1040,0x1060)] s8 t) H le_rfl
   (fun t a c ⟨h1,h2,h3,h12,z1,z2,z3,h9,h10,hc⟩ _ => by
    subst hc;exact ⟨rfl,rfl,by rw [h1,ra8],h2,h3,z1,z2,z3,h9,h10⟩)
  refine (AmtS.steps (k1:=2+n2+1+5+4+12+4+1) (K:=33+(21+(cE54*min ys.length d+10)))
   (runA.trans run8) (by om) (AmtS.bind H' (by om) ?_)).mono (by simp only [cE54];om) fun _ _ _ _ _ h => h
  rintro s9 a k9 n9 hk9 ⟨rfl,pc9,v10,v11,z1,z2,z3,g9,o9⟩
  have hF:(s54T nds).F=0xfffca0:=rfl
  have o9n:∀ a:Nat,a < MEMORY_BYTES -> (a < 0xfffca0+120 \/ 0xfffca0+128 ≤ a) -> (a < 0x1000 \/ 0x1060 ≤ a) ->
      s9.getMem (W64 a)=s8.getMem (W64 a):=fun a ha h1 h2 => o9 _ (by
   intro rg hrg;simp only [List.mem_cons,List.not_mem_nil,or_false] at hrg
   rw [tn ha.le];rcases hrg with rfl | rfl | rfl | rfl <;> dsimp only <;> (try rw [sp120,tn (by om)]) <;> om)
  have U9:=U8.nop i2 i4 (ju_ru g9) (g9 _ (by dc)) (g9 _ (by dc))
   (fun a ha hS => o9n a ha (by unfold Scr at hS;rw [hF] at hS;om) (by unfold Scr at hS;rw [hF] at hS;om)) z1 z2 z3
   (wr_rng o9 fun r hr => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> (try rw [sp120,tn (by om)]) <;> om)
  obtain ⟨s10,B10,x12v⟩:=ju_bP s9 pc9 (by rw [ju_spv U9.env];exact ju_okS 128 (by om) (by om))
  rw [ju_spv U9.env,o9n _ (by om) (by om) (by om),m8,m7,if_neg (ne' (by om) (by om) (by om)),m6,
   B5.mem,m4,if_pos rfl] at x12v
  have U10:=U9.blk i2 i4 (ju_ru B10.regs) (B10.regs _ (by dc)) (B10.regs _ (by dc)) B10.mem
  obtain ⟨s11,run11,pc11,ra11,rg11,m11⟩:=bcall (k:=201) (w:=0x3d0000ef#32) (off:=976#21)
   (tgt:=S54_PC_ms_append) (by dc) (by dc) rfl (by dc) s10 B10.pc
  have U11:=U10.blk i2 i4 (ju_ru rg11) (rg11 _ (by dc)) (rg11 _ (by dc)) m11
  have sz:=hI.size
  have ln:=hI.len
  have hlt:es.length < (s54T nds).room i:=by om
  obtain ⟨s12,run12,pc12,A12,N12,rg12,mo12⟩:=lz_app (e:=⟨merkleNodeOf a,x0,y,0⟩) pc11 U11.env nd U11.at_
   U11.node hlt (by rw [rg11 _ (by dc),B10.regs _ (by dc),v10])
   (by rw [rg11 _ (by dc),B10.regs _ (by dc),v11]) (merkle_hiBit_zero (inMerkle_merkleNodeOf a))
   (by rw [rg11 _ (by dc),x12v,Nat.mul_comm]) (by dsimp only;om) (by dsimp only;om)
  rw [ra11] at pc12
  have U12:=U11.app i2 i4 (ju_ru rg12) (rg12 _ (by dc)) A12 N12 mo12 hlt
  obtain ⟨s13,B13,x6q⟩:=ju_bQ s12 pc12
  rw [A12.2.2,sub1 _ (by om)] at x6q
  have U13:=U12.blk i2 i4 (ju_ru B13.regs) (B13.regs _ (by dc)) (B13.regs _ (by dc)) B13.mem
  obtain ⟨-,ei8,ei0,eiB⟩:=s54_eb_ok nds nd
  have mo12':∀ a:Nat,a < MEMORY_BYTES -> (a < 0x110000 \/ (0x113380 ≤ a /\ a < 0x190000) \/ 0x58c000 ≤ a) ->
      s12.getMem (W64 a)=s11.getMem (W64 a):=fun a ha h1 => mo12 _ (by
   intro rg hrg;simp only [List.mem_cons,List.not_mem_nil,or_false] at hrg
   rw [tn ha.le];rcases hrg with rfl | rfl <;> dsimp only <;> (try rw [hs]) <;> om)
  have q13:∀ a:Nat,a < MEMORY_BYTES -> (a < 0x110000 \/ (0x113380 ≤ a /\ a < 0x190000) \/ 0x58c000 ≤ a) -> (a < 0xfffca0+120 \/ 0xfffca0+128 ≤ a) ->
      (a < 0x1000 \/ 0x1060 ≤ a) -> s13.getMem (W64 a)=s8.getMem (W64 a):=fun a ha h1 h2 h3 => by
   rw [B13.mem,mo12' a ha h1,m11,B10.mem,o9n a ha h2 h3]
  obtain ⟨s14,run14,pc14,U14,r14,h14,W14⟩:=putO B13.pc U13 x6q (by om)
   (by rw [B13.regs _ (by dc),rg12 _ (by dc),rg11 _ (by dc),B10.regs _ (by dc),g9 _ (by dc),
    rg8 _ (by dc),r27g])
   (by rw [q13 _ (by om) (by om) (by om) (by om),m8,v112])
   (fun j hj => by rw [q13 _ (by om) (by om) (by om) (by om),m8];exact W7 j hj)
  have hnd2:(x0,y) ∉ done:=fun h => by
   have:=List.nodup_append.1 hnd
   exact this.2.2 (x0,y) h (x0,y) (List.mem_map.2 ⟨y,List.mem_cons_self,rfl⟩) rfl
  have IH:=ih (s:=s14) (fun z hz => hys z (List.mem_cons_of_mem _ hz)) pc14 U14 r14 h14 hC.2 W14
   (by rw [List.length_append,List.length_singleton];om) (hI.ask hm0 hnd2 rfl) nd'
  rw [List.length_append,List.length_singleton,hd'] at IH
  refine (AmtS.steps (k1:=1+1+12+1+6) (K:=cE54*min ys.length d+10)
   ((((B10.run.trans run11).trans run12).trans B13.run).trans run14) (by om) (IH.mono le_rfl ?_)).mono (by om)
   fun _ _ _ _ _ h => h
  rintro t' z k' m' hk' ⟨w1,w2,w3,w4,w5,w6⟩
  refine ⟨w1,w2,w3,w4,by rw [List.append_assoc] at w5;exact w5,?_⟩
  rw [w6,List.length_append,List.length_singleton];om
theorem UV.mkw {nds:List (List Node)} {i rd nx:Nat} {F:List PEnt} {sR t t':MachineState} {es:List PEnt}
    {out:List Nat} (h:UV nds i rd F nx sR t es out) (hi:2 ≤ i) (hi':i < 412) (hr:RegsPreserved UL t t')
    (h25:t'.getReg .x25=t.getReg .x25) (h26:t'.getReg .x26=t.getReg .x26)
    (hm:∀ a,a < MEMORY_BYTES -> ¬ Scr (s54T nds) a -> ¬ (0x124000 ≤ a /\ a < 0x130000) ->
     t'.getMem (W64 a)=t.getMem (W64 a))
    (z1:t'.getMem 0x1008#64=0#64) (z2:t'.getMem 0x1030#64=0#64) (z3:t'.getMem 0x1038#64=0#64)
    (hw:MemEqOutside (S54Wr (s54T nds)) t t') :
    UV nds i rd F nx sR t' es out:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have nd:(s54T nds).Nd i:=⟨hi,by change i < 2*412;omega⟩
 have hF:(s54T nds).F=0xfffca0:=rfl
 have nS:∀ a,a < 0x1000 \/ (0x1060 ≤ a /\ a < 0xfffca0+112) \/ 0xfffca0+144 ≤ a -> ¬ Scr (s54T nds) a:=fun a ha hs => by
  unfold Scr at hs;rw [hF] at hs;om
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have qE:aES=0x130000:=rfl
 have qL:aHL=0x118000:=rfl
 have qN:aHN=0x172000:=rfl
 have ob:=h.ob
 have nx:=h.nxb
 have fb:=h.fb
 refine ⟨SEnv.frameN h.env (fun r hr' => hr r (by revert r hr';dc))
     (fun a ha h0 => hm a ha (nS a (by om)) (by om)) z1 z2 z3,
  ⟨⟨(hr _ (by dc)).trans h.at_.1.1,(hr _ (by dc)).trans h.at_.1.2⟩,(hr _ (by dc)).trans h.at_.2.1,
   h25.trans h.at_.2.2⟩,
  S54NodeL.frameZ nd (fun a ha => hm a (s54Own_scr nds (by om) ha).2 (s54Own_scr nds (by om) ha).1
   (fun c => (s54_own_wrk nds (by om) ha).1 (Or.inl ⟨by om,by omega⟩))) h.node,
  (hm _ (by rw [hs];om) (nS _ (by rw [hs];om)) (by rw [hs];om)).trans h.full,
  fun j hj => (hm _ (by om) (nS _ (by om)) (by om)).trans (h.arr j hj),
  h26.trans h.s10,
  fun x hx => by
   rw [hm _ (by om) (nS _ (by om)) (by om)]
   exact (h.hl x hx).congr fun j hj => by
    have:=(mem_wl hj).2
    exact hm _ (by om) (nS _ (by om)) (by om),
  fun a ha n1 n2 n3 => (hm a ha n1 (by om)).trans (h.fr a ha n1 n2 n3),
  ju_rt h.regs hr,h.nxb,h.fb,h.ob,h.wr.trans hw⟩
theorem ju_ents_pre {s:MachineState} {eb:Nat} {F es:List PEnt} (h:EntsAt s eb es) (hp:F <+: es) :
    EntsAt s eb F:=fun j hj => by
 obtain ⟨t,rfl⟩:=hp
 have:=h j (by rw [List.length_append];om)
 rwa [List.getD_append _ _ _ _ hj] at this
theorem ju_ofn (w:Word):w=W64 w.toNat :=
 BVE (by rw [BVO,NML (BitVec.isLt _)])
set_option maxHeartbeats 8000000 in
theorem ju_x {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {i rd nx k x:Nat} {F:List PEnt}
    {l r:PSt} {ur:List Nat} {sR:MachineState} (G:UK nds i l r F ur sR)
    (hq:IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2) (hnx:nx=l.es.length) :
    ∀ (xs:List Nat) {s:MachineState} {es:List PEnt} {out:List Nat} {done:List (Nat × Nat)},
     (∀ x ∈ xs,x < l.es.length) -> s.pc=ad MB 164 -> UV nds i rd F nx sR s es out ->
     s.getReg .x27=W64 (hd1 xs) -> Chain 48 sR ((s54T nds).eb (2*i)) xs -> Wds s aMK 6144 (fun _ => 0) ->
     out.length ≤ (s54T nds).cap i -> UseI F done es out ->
     (done ++ pairsP ((s54T nds).bt (2*i)) l r xs ur).Nodup ->
     AmtS s (useP c k x l r F ((pairsP ((s54T nds).bt (2*i)) l r xs ur).take ((s54T nds).cap i - out.length)) es out)
      (130*xs.length+28*wlS F xs+cE54*((s54T nds).cap i - out.length)+2) fun t y _ m =>
      t.pc=ad MB 217 /\ UV nds i rd F nx sR t y.1 y.2 /\ Wds t aMK 6144 (fun _ => 0) /\
      UseI F (done ++ (pairsP ((s54T nds).bt (2*i)) l r xs ur).take ((s54T nds).cap i - out.length)) y.1 y.2 /\
      y.1.length=es.length+m:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hVH:VM_HI=0xfc0000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have q1:aMK=0x124000:=rfl
 have hF:(s54T nds).F=0xfffca0:=rfl
 have i2:=G.i2
 have i4:=G.i4
 have nd:(s54T nds).Nd i:=⟨i2,by change i < 2*412;omega⟩
 have nl:(s54T nds).Nd (2*i):=⟨by om,by change 2*i < 2*412;omega⟩
 have nr:(s54T nds).Nd (2*i+1):=⟨by om,by change 2*i+1 < 2*412;omega⟩
 obtain ⟨-,el8,el0,elB⟩:=s54_eb_ok nds nl
 obtain ⟨-,ur8,ur0,urB⟩:=s54_ub_ok nds nr
 obtain ⟨m1,ma,-,m20,-⟩:=s54_mod_ok nds nr
 have btr:(s54T nds).bt (2*i+1)=s54Mod (2*i+1):=rfl
 have bq:(s54T nds).bt (2*i+1)=(s54T nds).bt (2*i):=jm_btc nds (by om) i4 (by om)
 have rml:=(s54_room_le nds nl).1
 have rmr:=(s54_room_le nds nr).1
 have rmi:(s54T nds).room i=2*(s54T nds).cap i:=if_pos (show i < 412 by om)
 have cpi:=(s54_room_le nds nd).1
 have rl:=G.rl
 have rr:=G.rr
 have rl6:=(s54_room_le nds nl).2.2.1 (by om)
 have rr6:=(s54_room_le nds nr).2.2.1 (by om)
 have fc:=G.fc
 intro xs
 induction xs with
 | nil =>
  intro s es out done _ hpc hU r27 _ hW hn hI _
  obtain ⟨s1,B1⟩:=ju_bE4 s hpc
  rw [r27,if_pos (show W64 (hd1 [])=0#64 from rfl)] at B1
  rw [show pairsP ((s54T nds).bt (2*i)) l r [] ur=[] from rfl,List.take_nil,useP,List.append_nil]
  refine (AmtS.steps (k1:=1) (K:=0) B1.run le_rfl (AmtS.pure ?_)).mono (by om) fun _ _ _ _ _ h => h
  exact ⟨B1.pc,hU.blk i2 i4 (ju_ru B1.regs) (B1.regs _ (by dc)) (B1.regs _ (by dc)) B1.mem,
   fun j hj => (B1.mem _).trans (hW j hj),hI,rfl⟩
 | cons x0 xs ih =>
  intro s es out done hxs hpc hU r27 hC hW hn hI hnd
  have hx:x0 < l.es.length:=hxs x0 List.mem_cons_self
  have ho:out.length ≤ 11264:=by om
  obtain ⟨s1,B1⟩:=ju_bE4 s hpc
  rw [r27,if_neg (by
   simp only [hd1];intro h;have:=congrArg BitVec.toNat h;rw [tnat (by om)] at this;simp at this)] at B1
  have U1:=hU.blk i2 i4 (ju_ru B1.regs) (B1.regs _ (by dc)) (B1.regs _ (by dc)) B1.mem
  obtain ⟨s2,B2,x14⟩:=ju_bF s1 B1.pc
  have U2:=U1.blk i2 i4 (ju_ru B2.regs) (B2.regs _ (by dc)) (B2.regs _ (by dc)) B2.mem
  have r27b:s2.getReg .x27=W64 (x0+1):=by rw [B2.regs _ (by dc),B1.regs _ (by dc),r27];rfl
  obtain ⟨s3,n3,c3,hn3,run3,pc3,rg3,o3,W3⟩:=ju_mark (k:=166) (w:=0x4e4000ef#32) (off:=1252#21)
   (by dc) (by dc) rfl (by dc) B2.pc U2.env i2 i4 U2.at_.1 r27b x14 (Or.inr rfl) (by om:x0 < nx)
   (by om) U2.hl (ju_ents_pre U2.node.ents hI.pre).lws (by om) (by om) G.fnd
   (fun e he => by have:=G.fri e he;om) (g:=fun _ => 0)
   (fun j hj => (B2.mem _).trans ((B1.mem _).trans (hW j hj))) (fun _ _ _ => rfl)
  have W3':Wds s3 aMK 6144 (mark F x0):=fun j hj => by rw [W3 j hj];simp
  have o3n:∀ a:Nat,a < MEMORY_BYTES -> (a < 0xfffca0+120 \/ 0xfffca0+128 ≤ a) -> ¬ (0x124000 ≤ a /\ a < 0x130000) ->
      s3.getMem (W64 a)=s2.getMem (W64 a):=fun a ha h1 h2 => o3 _ (by
   intro rg hrg;simp only [List.mem_cons,List.not_mem_nil,or_false] at hrg
   rw [tn ha.le];rcases hrg with rfl | rfl <;> dsimp only <;> om)
  have U3:=U2.mkw i2 i4 (ju_ru rg3) (rg3 _ (by dc)) (rg3 _ (by dc))
   (fun a ha hS hK => o3n a ha (by unfold Scr at hS;rw [hF] at hS;om) hK)
   ((o3n 0x1008 (by om) (by om) (by om)).trans U2.env.z8)
   ((o3n 0x1030 (by om) (by om) (by om)).trans U2.env.z48)
   ((o3n 0x1038 (by om) (by om) (by om)).trans U2.env.z56)
   (wr_rng o3 fun r hr => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> om)
  obtain ⟨s4,B4,x10g⟩:=ju_bG s3 pc3
  rw [rg3 _ (by dc),r27b,sub1 x0 (by om)] at x10g
  have U4:=U3.blk i2 i4 (ju_ru B4.regs) (B4.regs _ (by dc)) (B4.regs _ (by dc)) B4.mem
  obtain ⟨s5,run5,pc5,a10,a11,rg5,m5⟩:=ju_kids (k:=168) (w:=0x368000ef#32) (off:=872#21) (by dc)
   (by dc) rfl (by dc) B4.pc U4.env i2 i4 U4.at_.1 x10g (ju_ofn _)
  have U5:=U4.blk i2 i4 (ju_ru rg5) (rg5 _ (by dc)) (rg5 _ (by dc)) m5
  have EL:=ents_own54 nl rl (fun a ha => U5.kid i2 i4 (Or.inl rfl) ha) G.el
  obtain ⟨VL,-⟩:=EL x0 hx
  obtain ⟨s6,n6,c6,hn6,run6,pc6,x30r,rg6,m6⟩:=ju_resB pc5 U5.env i2 i4 U5.at_.1 a10 (by om) (by om) VL
  have U6:=U5.blk i2 i4 (ju_ru rg6) (rg6 _ (by dc)) (rg6 _ (by dc)) m6
  obtain ⟨s7,B7,x28j⟩:=ju_bJ s6 pc6
  rw [U6.at_.1.1,show (1#64:Word).toNat % 64=1 from rfl,lz_shl1 i (by om),add_nat] at x28j
  have U7:=U6.blk i2 i4 (ju_ru B7.regs) (B7.regs _ (by dc)) (B7.regs _ (by dc)) B7.mem
  obtain ⟨ub,ok1,ok2⟩:=ju_ub (e:=1) U7.env i2 i4 (by om) U7.at_.1.2 x28j
  obtain ⟨s8,run8,pc8,x5e,rg8,m8⟩:=callHead (k:=177) (w:=0x31c000ef#32) (off:=0x31c#21) (by dc)
   (by dc) rfl (by dc) s7 B7.pc ok1 ok2
  rw [ub] at x5e
  have U8:=U7.blk i2 i4 (ju_ru rg8) (rg8 _ (by dc)) (rg8 _ (by dc)) m8
  set v:=(l.es.getD x0 default).v with hv
  set res:=v.toNat % (s54T nds).bt (2*i+1) with hres
  have rlt:res < (s54T nds).bt (2*i+1):=Nat.mod_lt _ (by om)
  have x30e:s8.getReg .x30=W64 (8*res):=by rw [rg8 _ (by dc),B7.regs _ (by dc),x30r]
  have bA:s8.getReg .x5+s8.getReg .x30=W64 ((s54T nds).ub (2*i+1)+8*res):=by
   rw [x5e,x30e,add_nat]
  obtain ⟨s9,run9,pc9,rg9,m9⟩:=ju_bK s8 pc8 (by rw [ju_spv U8.env];exact ju_okS 112 (by om) (by om))
   (by rw [bA,tn (by om)];om) (by rw [bA];exact ok_sub_lo (by om) (by om))
  set ys:=inResidue ((s54T nds).bt (2*i+1)) r.es ur res with hys
  have B0:=G.bk res rlt
  rw [← hys] at B0
  have ysL:∀ y ∈ ys,y < r.es.length:=fun y hy => G.urr y (List.mem_filter.1 hy).1
  have h1:=hd1_lt ysL
  have h2:=hd1_rev_lt ysL
  have ownB:S54Own (s54T nds) (2*i+1) ((s54T nds).ub (2*i+1)+8*res) :=
   Or.inr ⟨nr,Or.inr (Or.inr ⟨by om,by omega⟩)⟩
  rw [ju_spv U8.env,bA,U8.kid i2 i4 (Or.inr rfl) ownB,B0.1,wu_lo (by om) (by om)] at m9
  have U9:=U8.scrw i2 i4 (ju_ru rg9) (rg9 _ (by dc)) (rg9 _ (by dc)) (by om) (by om) m9
  have r27_9:s9.getReg .x27=W64 (x0+1):=by
   rw [rg9 _ (by dc),rg8 _ (by dc),B7.regs _ (by dc),rg6 _ (by dc),rg5 _ (by dc),
    B4.regs _ (by dc),rg3 _ (by dc),r27b]
  have W9:Wds s9 aMK 6144 (mark F x0):=fun j hj => by
   rw [m9,if_neg (ne' (by om) (by om) (by om)),m8,B7.mem,m6,m5,B4.mem];exact W3' j hj
  have pe:pairsP ((s54T nds).bt (2*i)) l r (x0 :: xs) ur =
      (ys.map fun y => (x0,y)) ++ pairsP ((s54T nds).bt (2*i)) l r xs ur:=by
   rw [pairs_cons,filt_res,← bq];rfl
  rw [pe] at hnd ⊢
  have Y:=ju_y plain G hq hx ys (s:=s9) (es:=es) (out:=out) (done:=done) ysL pc9 U9 r27_9
   (by rw [m9,if_pos rfl]) B0.2 W9 hn hI (hnd.sublist (by rw [← List.append_assoc];exact List.sublist_append_left _ _))
  rw [take_pairs,useP_append,List.map_take]
  set A:=(ys.map fun y => (x0,y)).take ((s54T nds).cap i - out.length) with hA
  have Al:A.length=min ((s54T nds).cap i - out.length) ys.length:=by rw [hA,List.length_take,List.length_map]
  have ws:wlS F (x0 :: xs)=(withL F x0).length+wlS F xs:=by simp [wlS]
  have run9':=((((((((B1.run.trans B2.run).trans run3).trans B4.run).trans run5).trans run6).trans B7.run).trans
   run8).trans run9)
  refine (AmtS.steps (k1:=1+1+(14*(withL F x0).length+17)+1+12+22+2+6+3)
   (K:=cE54*min ys.length ((s54T nds).cap i - out.length)+10+(14*(withL F x0).length+39 +
    (130*xs.length+28*wlS F xs+cE54*((s54T nds).cap i - out.length - A.length)+2)))
   run9' (by om) (AmtS.bind Y (by om) ?_)).mono ?_ fun _ _ _ _ _ h => h
  swap
  · rw [ws,List.length_cons,Al];simp only [cE54]
    have:min ys.length ((s54T nds).cap i - out.length)=min ((s54T nds).cap i - out.length) ys.length:=Nat.min_comm _ _
    rw [this]
    have e2:300*min ((s54T nds).cap i - out.length) ys.length +
        300*((s54T nds).cap i - out.length - min ((s54T nds).cap i - out.length) ys.length) =
        300*((s54T nds).cap i - out.length):=by rw [← Nat.mul_add];congr 1;om
    om
  rintro sC ⟨es',out'⟩ kC mC hkC ⟨pC,UC,vC,WC,IC,LC⟩
  dsimp only at UC IC LC vC ⊢
  simp only [cE54] at hkC ⊢
  have ol:out'.length=out.length+A.length:=by rw [IC.len,List.length_append,hI.len]
  have Ale:A.length ≤ (s54T nds).cap i - out.length:=by om
  have ho':out'.length ≤ 11264:=by om
  obtain ⟨sD,BD,x14D⟩:=ju_bS sC pC
  have UD:=UC.blk i2 i4 (ju_ru BD.regs) (BD.regs _ (by dc)) (BD.regs _ (by dc)) BD.mem
  obtain ⟨sE,nE,cE,hnE,runE,pcE,rgE,oE,WE⟩:=ju_mark (k:=210) (w:=0x434000ef#32) (off:=1076#21)
   (by dc) (by dc) rfl (by dc) BD.pc UD.env i2 i4 UD.at_.1 ((BD.regs _ (by dc)).trans vC) x14D
   (Or.inl rfl) (by om:x0 < nx) (by om) UD.hl (ju_ents_pre UD.node.ents IC.pre).lws (by om) (by om)
   G.fnd (fun e he => by have:=G.fri e he;om) (g:=mark F x0)
   (fun j hj => (BD.mem _).trans (WC j hj)) (fun _ _ h => h)
  have WE':Wds sE aMK 6144 (fun _ => 0):=fun j hj => by rw [WE j hj];simp
  have oEn:∀ a:Nat,a < MEMORY_BYTES -> (a < 0xfffca0+120 \/ 0xfffca0+128 ≤ a) -> ¬ (0x124000 ≤ a /\ a < 0x130000) ->
      sE.getMem (W64 a)=sD.getMem (W64 a):=fun a ha h1 h2 => oE _ (by
   intro rg hrg;simp only [List.mem_cons,List.not_mem_nil,or_false] at hrg
   rw [tn ha.le];rcases hrg with rfl | rfl <;> dsimp only <;> om)
  have UE:=UD.mkw i2 i4 (ju_ru rgE) (rgE _ (by dc)) (rgE _ (by dc))
   (fun a ha hS hK => oEn a ha (by unfold Scr at hS;rw [hF] at hS;om) hK)
   ((oEn 0x1008 (by om) (by om) (by om)).trans UD.env.z8)
   ((oEn 0x1030 (by om) (by om) (by om)).trans UD.env.z48)
   ((oEn 0x1038 (by om) (by om) (by om)).trans UD.env.z56)
   (wr_rng oE fun r hr => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> dsimp only <;> om)
  obtain ⟨sF,nF,hnF,runF,pcF,x5F,rgF,mF⟩:=ju_cap (k:=211) (w:=0x24c000ef#32) (off:=588#21) (by dc)
   (by dc) rfl (by dc) pcE UE.env (by om) i4 UE.at_.1
  have UF:=UE.blk i2 i4 (ju_ru rgF) (rgF _ (by dc)) (rgF _ (by dc)) mF
  obtain ⟨sG,BG⟩:=ju_bT sF pcF
  rw [UF.s10,x5F] at BG
  have UG:=UF.blk i2 i4 (ju_ru BG.regs) (BG.regs _ (by dc)) (BG.regs _ (by dc)) BG.mem
  have WG:Wds sG aMK 6144 (fun _ => 0):=fun j hj => by rw [BG.mem,mF];exact WE' j hj
  have vG:sG.getReg .x27=W64 (x0+1):=by
   rw [BG.regs _ (by dc),rgF _ (by dc),rgE _ (by dc),BD.regs _ (by dc),vC]
  have runG:=((BD.run.trans runE).trans runF).trans BG.run
  by_cases full:out'.length=(s54T nds).cap i
  · rw [if_pos (by rw [full])] at BG
    have z0:(s54T nds).cap i - out.length - ys.length=0:=by om
    rw [z0,List.take_zero,useP]
    refine (AmtS.steps (k1:=1+(14*(withL F x0).length+17)+5+1) (K:=0) runG (by om)
     (AmtS.pure ?_)).mono (by om) fun _ _ _ _ _ h => h
    exact ⟨BG.pc,UG,WG,by rw [List.append_nil];exact IC,by omega⟩
  rw [if_neg (fun e => full ((ofNat_inj (by om) (by om)).1 e))] at BG
  have Aeq:A=ys.map fun y => (x0,y):=by
   rw [hA];exact List.take_of_length_le (by rw [List.length_map];om)
  have Al':A.length=ys.length:=by rw [Aeq,List.length_map]
  obtain ⟨sH,BH,x10H⟩:=ju_bU sG BG.pc
  rw [vG,sub1 x0 (by om)] at x10H
  have UH:=UG.blk i2 i4 (ju_ru BH.regs) (BH.regs _ (by dc)) (BH.regs _ (by dc)) BH.mem
  obtain ⟨sI,runI,pcI,a10I,a11I,rgI,mI⟩:=ju_kids (k:=214) (w:=0x2b0000ef#32) (off:=688#21) (by dc)
   (by dc) rfl (by dc) BH.pc UH.env i2 i4 UH.at_.1 x10H (ju_ofn _)
  have UI:=UH.blk i2 i4 (ju_ru rgI) (rgI _ (by dc)) (rgI _ (by dc)) mI
  obtain ⟨sJ,BJ,x27J⟩:=ju_bV sI pcI (by rw [a10I,tn (by om)];om)
   (by rw [a10I,ad8];exact ok_sub_lo (by om) (by om))
  have own16:S54Own (s54T nds) (2*i) ((s54T nds).eb (2*i)+24*x0+16):=Or.inr ⟨nl,Or.inl ⟨by om,by omega⟩⟩
  have x27v:sJ.getReg .x27=W64 (hd1 xs):=by
   rw [x27J,a10I,ad8,ju_hu48,← hC.1];unfold fld Sr.lw;rw [UI.kid i2 i4 (Or.inl rfl) own16]
  have UJ:=UI.blk i2 i4 (ju_ru BJ.regs) (BJ.regs _ (by dc)) (BJ.regs _ (by dc)) BJ.mem
  have IH:=ih (s:=sJ) (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) BJ.pc UJ x27v hC.2
   (fun j hj => by rw [BJ.mem,mI,BH.mem];exact WG j hj) (by om) IC (by rw [Aeq,List.append_assoc];exact hnd)
  rw [ol,Al',← Nat.sub_sub] at IH
  refine (AmtS.steps (k1:=1+(14*(withL F x0).length+17)+5+1+1+12+2)
   (K:=130*xs.length+28*wlS F xs+cE54*((s54T nds).cap i - out.length - ys.length)+2)
   (((runG.trans BH.run).trans runI).trans BJ.run) (by om) (IH.mono le_rfl ?_)).mono ?_ fun _ _ _ _ _ h => h
  · rintro t' z k' m' hk' ⟨w1,w2,w3,w4,w5⟩
    exact ⟨w1,w2,w3,by rw [List.append_assoc] at w4;exact w4,by omega⟩
  · rw [Al'];simp only [cE54];om
theorem ju_chainF {s t:MachineState} {eb n:Nat} (h:SameF 48 s t eb n) :
    ∀ {L:List Nat},(∀ j ∈ L,j < n) -> Chain 48 s eb L -> Chain 48 t eb L
 | [],_,_ => trivial
 | j :: L,hL,⟨e,c⟩ => ⟨(h j (hL j List.mem_cons_self)).trans e,
     ju_chainF h (fun k hk => hL k (List.mem_cons_of_mem _ hk)) c⟩
theorem ju_tail_mono {m m' u u' z:Nat} (hm:m ≤ m') (hu:u ≤ u'):tail54 m u z ≤ tail54 m' u' z:=by
 unfold tail54
 have h1:Nat.clog 2 m ≤ Nat.clog 2 m':=Nat.clog_mono_right 2 hm
 have h2:Nat.clog 2 m*(16*m+21) ≤ Nat.clog 2 m'*(16*m'+21):=Nat.mul_le_mul h1 (by om)
 om
set_option maxHeartbeats 4000000 in
theorem ju_use {nds:List (List Node)} {c:Ctx} (plain:Signer.Plain c) {i rd nl nr k x:Nat} {l r:PSt}
    {ul ur:List Nat} {rdL rdR:Nat} {s0 u:MachineState} {F:List PEnt} {st:Nat} {q:List (Nat × Nat)}
    (hq:IsAsk (c.ask k x 0) ((s54T nds).hdJ i) (s54T nds).x2) (h1:2 ≤ i) (hi:i < 412)
    (hpc:u.pc=ad MB 131) (hA:AtS (s54T nds) u i F.length) (J:JM nds i rd nl nr l.es r.es s0 u F st q)
    (hDl:S54NodeD (s54T nds) s0 (2*i) rdL l.es nl ul)
    (hDr:S54NodeD (s54T nds) s0 (2*i+1) rdR r.es nr ur) :
    AmtS u (useP c k x l r F ((pairsP ((s54T nds).bt (2*i)) l r ul ur).take ((s54T nds).cap i)) F [])
     (3*l.es.length+11*F.length+40+(130*ul.length+28*F.length+cE54*(s54T nds).cap i+2))
     fun w y _ m => w.pc=ad MB 217 /\ UV nds i rd F l.es.length u w y.1 y.2 /\ Wds w aMK 6144 (fun _ => 0) /\
      UseI F ((pairsP ((s54T nds).bt (2*i)) l r ul ur).take ((s54T nds).cap i)) y.1 y.2 /\ y.1.length=F.length+m:=by
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hV:VM_LO=0xf80000:=rfl
 have hEH:S54_ENT_HI=0x58c000:=rfl
 have hTL:S54_TAB_LO=0x5b8000:=rfl
 have hTH:S54_TAB_HI=0xddf000:=rfl
 have q1:aMK=0x124000:=rfl
 have q0:aHL=0x118000:=rfl
 have q3:aHN=0x172000:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have nd:(s54T nds).Nd i:=⟨h1,by change i < 2*412;omega⟩
 have nl':(s54T nds).Nd (2*i):=⟨by om,by change 2*i < 2*412;omega⟩
 have nr':(s54T nds).Nd (2*i+1):=⟨by om,by change 2*i+1 < 2*412;omega⟩
 obtain ⟨-,ul8,ul0,ulB⟩:=s54_ub_ok nds nl'
 obtain ⟨-,ur8,ur0,urB⟩:=s54_ub_ok nds nr'
 obtain ⟨mo1,moa,-,-,-⟩:=s54_mod_ok nds nr'
 obtain ⟨ml1,mla,-,-,-⟩:=s54_mod_ok nds nl'
 have btr:(s54T nds).bt (2*i+1)=s54Mod (2*i+1):=rfl
 have rl6:=(s54_room_le nds nl').2.2.1 (by om)
 have rr6:=(s54_room_le nds nr').2.2.1 (by om)
 have rl:=J.kv.rl
 have rr:=J.kv.rr
 have rmi:(s54T nds).room i=2*(s54T nds).cap i:=if_pos (show i < 412 by om)
 have cpi:=(s54_room_le nds nd).1
 have fc:F.length ≤ (s54T nds).cap i:=J.mi.len
 have hrng:∀ e ∈ F,e.li < nl /\ e.ri < nr:=fun e he => by
  have:=J.mi.rng (ixs e) (List.mem_append_left _ (List.mem_map_of_mem he))
  unfold ixs at this;dsimp only at this;om
 have nlX:=J.nlX
 have nrY:=J.nrY
 have fnd:(F.map ixs).Nodup:=(List.nodup_append.1 J.mi.nodup).1
 have uL:=hDl.use
 have uR:=hDr.use
 unfold S54UseB at uL uR
 rw [if_pos (by om)] at uL
 rw [if_neg (by om)] at uR
 have hub:u.getMem (W64 ((s54T nds).ub (2*i)))=W64 (hd1 ul+2 ^ 32*hd1 ul.reverse) :=
  (J.kv.bl _ le_rfl (by have:0 < s54Alloc (2*i):=Nat.two_pow_pos _;om)).trans uL.1
 have CL:Chain 48 u ((s54T nds).eb (2*i)) ul:=ju_chainF J.kv.ul hDl.lt uL.2
 have BR:S54Bkts 48 u ((s54T nds).ub (2*i+1)) ((s54T nds).eb (2*i+1)) ((s54T nds).bt (2*i+1)) r.es ur :=
  fun y hy => ⟨(J.kv.br _ (by om) (by om)).trans (uR y hy).1,
   ju_chainF J.kv.ur (fun j hj => hDr.lt j (List.mem_filter.1 hj).1) (uR y hy).2⟩
 have h1u:=hd1_lt hDl.lt
 have h2u:=hd1_rev_lt hDl.lt
 have hcnt:u.getMem (W64 (Tab.sa (2*i)))=W64 l.es.length :=
  (J.kv.sw _ le_rfl (by om)).trans hDl.cnt
 obtain ⟨t,n,cy,hn,run,pct,Et,At,x26,x27,Ht,fullt,rgt,frt,wrt⟩:=ju_pre hpc J.env h1 hi hA J.node hcnt (by om)
  (fun e he => by have:=hrng e he;om) (by om) hub (by om) (by om)
 have mR:∀ a,a < MEMORY_BYTES -> ¬ (0x118000 ≤ a /\ a < 0x190000) -> ¬ S54Own (s54T nds) i a ->
     t.getMem (W64 a)=u.getMem (W64 a):=fun a ha n2 n3 =>
  frt a ha (fun h => n3 (Or.inl ⟨by om,by omega⟩)) (by om) (by om)
 have U:UV nds i rd F l.es.length u t F []:=by
  refine ⟨Et,At,J.node.frameW nd (fun a ho hn => ?_) ,fullt,fun j hj => absurd hj (by simp),by rw [x26];rfl,Ht,
   fun a ha _ n2 n3 => mR a ha n2 n3,rgt,by om,by om,by simp,wrt⟩
  have w:=(s54_own_wrk nds (by om) ho).1
  exact frt a (s54Own_scr nds (by om) ho).2 (by om) (by om) (by om)
 have Zt:Wds t aMK 6144 (fun _ => 0):=fun j hj =>
  (frt _ (by om) (by rw [hs];om) (by om) (by om)).trans (J.mark j hj)
 have G:UK nds i l r F ur u:=⟨h1,hi,J.kv.el,J.kv.er,rl,rr,BR,hDr.lt,hDr.nodup,
  fun e he => by have:=hrng e he;om,fun e he => by have:=hrng e he;om,fnd,fc⟩
 have X:=ju_x plain G hq rfl ul (s:=t) (es:=F) (out:=[]) (done:=[]) hDl.lt pct U x27 CL Zt (Nat.zero_le _)
  (UseI.init fnd) (by rw [List.nil_append];exact nodup_pairsP hDl.nodup hDr.nodup)
 rw [List.length_nil,Nat.sub_zero,List.nil_append] at X
 refine AmtS.steps (k1:=3*l.es.length+11*F.length+40) run (by om) (X.mono ?_ fun _ _ _ _ _ h => h)
 have:=wlS_le (F:=F) hDl.nodup
 om
set_option maxHeartbeats 8000000 in
theorem s54_join_stmt:S54JoinStmt:=by
 intro nds c i k x a l r nl nr ul ur es st q s plain hE hNd hi hq hpc hA hmk hN hst hW hI hDl hDr h1 h2 h3 h4 h5
 have hM:MEMORY_BYTES=2 ^ 24:=rfl
 have hs:∀ j,Tab.sa j=0x110000+32*j:=fun _ => rfl
 have i2:2 ≤ i:=hNd.1
 have hcap:=(s54_room_le nds hNd).1
 have rmi:(s54T nds).room i=2*(s54T nds).cap i:=if_pos (show i < 412 by om)
 have eL:=hI.len
 have nl':(s54T nds).Nd (2*i):=⟨by om,by change 2*i < 2*412;omega⟩
 have nr':(s54T nds).Nd (2*i+1):=⟨by om,by change 2*i+1 < 2*412;omega⟩
 have K0:JK nds i nl nr l.es r.es s s st :=
  ⟨fun _ _ _ => rfl,hDl.ents,hDr.ents,
   fun _ => ⟨hDl.cnt,hDl.room,by have:=hDl.rdl;have:=hDl.le;om,hDl.ents,hDl.nx (by om),hDl.bk (by om)⟩,
   fun _ => ⟨hDr.cnt,hDr.room,by have:=hDr.rdl;have:=hDr.le;om,hDr.ents,hDr.nx (by om),hDr.bk (by om)⟩,
   fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,hDl.room,hDr.room,hDl.full,hDr.full⟩
 have J0:JM nds i es.length nl nr l.es r.es s s es st q :=
  ⟨hE,hA,fun _ _ => rfl,MemEqOutside.refl _ _,fun _ _ _ _ _ => rfl,hmk,hN,hst,hW,hI,K0,hDl.le,hDr.le,h5⟩
 have J1:=jm_loop plain i2 hi hq ((s54T nds).cap i+nl+nr) es st q s J0 hpc (by om)
 unfold nodeP
 refine (AmtS.bind J1 (by simp only [cE54,cH54,wJoin54];om) ?_).mono le_rfl fun _ _ _ _ _ h => h
 rintro u F k1 m1 hk1 ⟨⟨pu,Au,st',q',J⟩,hlen⟩
 have fc:F.length ≤ (s54T nds).cap i:=J.mi.len
 have X:=ju_use plain hq i2 hi pu Au J hDl hDr
 refine AmtS.bind X (by simp only [cE54,cH54,wJoin54] at hk1 ⊢;om) ?_
 rintro w ⟨es',out⟩ k2 m2 hk2 ⟨pw,U,Zw,I,L⟩
 dsimp only at U I L ⊢
 have dl:((pairsP ((s54T nds).bt (2*i)) l r ul ur).take ((s54T nds).cap i)).length ≤ (s54T nds).cap i:=by
  rw [List.length_take];om
 have ol:=I.len
 have osz:=I.size
 have hnd:out.Nodup:=I.nodup ((nodup_pairsP hDl.nodup hDr.nodup).sublist (List.take_sublist _ _))
 have pl:=I.pre.length_le
 obtain ⟨z,n,cz,hn,run,P⟩:=tail_spec54 (out:=out) U.env hNd pw U.at_.1 Zw U.at_.2.2 U.s10 U.node U.full
  (by have:=U.node.le;have:=J.node.le;om) pl U.arr (by om) (fun j hj => I.lt hj) hnd
 have hK:=ju_tail_mono (z:=zw54 i) (show es'.length ≤ 2*(s54T nds).cap i by om) (show out.length ≤ (s54T nds).cap i by om)
 refine (AmtS.steps (k1:=tail54 (2*(s54T nds).cap i) ((s54T nds).cap i) (zw54 i)) (K:=0) run (by om)
  (AmtS.pure ?_)).mono (by simp only [cE54,cH54,wJoin54] at hk1 hk2 ⊢;om) fun _ _ _ _ _ h => h
 have own2:∀ j,j=2*i \/ j=2*i+1 -> ∀ b,S54Own (s54T nds) j b -> z.getMem (W64 b)=u.getMem (W64 b):=by
  intro j hj b hb
  have nj:(s54T nds).Nd j:=by rcases hj with rfl | rfl <;> assumption
  have:=s54Own_range nds (by rcases hj with rfl | rfl <;> om) hb
  have sc:=s54Own_scr nds (by rcases hj with rfl | rfl <;> om) hb
  have wk:=s54_own_wrk nds (by rcases hj with rfl | rfl <;> om) hb
  refine (P.chg b sc.2 sc.1 wk.1 wk.2 fun j' c1 c2 c3 ho => ?_).trans (U.kid i2 hi hj hb)
  subst c3
  exact absurd (s54T_sep nds j j' b (by rcases hj with rfl | rfl <;> om) (by rcases hj with rfl | rfl <;> om) (by om) (by om) hb ho) (by om)
 have ents:∀ j,j=2*i \/ j=2*i+1 -> ∀ E:List PEnt,E.length ≤ (s54T nds).room j ->
     EntsAt u ((s54T nds).eb j) E -> EntsAt z ((s54T nds).eb j) E:=fun j hj E hE he =>
  he.congr fun b b1 b2 => own2 j hj b (Or.inr ⟨by rcases hj with rfl | rfl <;> assumption,Or.inl ⟨b1,by omega⟩⟩)
 refine ⟨⟨P.env,(J.regs.trans U.regs (fun _ h => h) (by dc)).trans P.regs (fun _ h => h) (fun _ h => h),
     (J.mem.trans U.wr).trans P.mem,fun b b1 b2 b3 b4 b5 => ?_,P.pc,P.at_,P.mark,P.node⟩,
  ents _ (Or.inl rfl) _ J.kv.rl J.kv.el,ents _ (Or.inr rfl) _ J.kv.rr J.kv.er,by dsimp only;om,by dsimp only;om,?_,by dsimp only;om,by dsimp only;omega⟩
 · have nI:¬ S54Own (s54T nds) i b:=b5 i (by om) (by change i < 2*412;om) (Or.inl rfl)
   rw [P.chg b b1 b2 b3 b4 fun j c1 c2 c3 => b5 j c1 c2 (Or.inl c3),
    U.fr b b1 b2 (fun h => b3 (Or.inl h)) nI,
    J.same b b1 b2 b4 fun h => ?_]
   rcases h with h | h | h
   · exact nI h
   · exact b5 _ (by om) (by change 2*i < 2*412;om) (Or.inr (Or.inl rfl)) h
   · exact b5 _ (by om) (by change 2*i+1 < 2*412;om) (Or.inr (Or.inr rfl)) h
 · dsimp only;exact (List.length_filter_le _ _).trans (by om)
theorem s54_ms_search_safe:S54MsSpec2:=s54_ms_search_safe_of_join s54_join_stmt
end ShrincsGolfCandidate.S2769.Machine.S54Kg.Srch
end
