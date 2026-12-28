import ShrincsGolfCandidate.Match.Machine.SignTop
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1 nodeHiBit)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
def fOpenCode : List (BitVec 32):=[
  0x000012b7#32, 0x1102b303#32, 0x1182b383#32, 0x4002b503#32, 0x00100b93#32,
  0x007b95b3#32, 0x006585b3#32, 0x00359593#32, 0x00155513#32, 0x00a58933#32,
  0x000609b7#32, 0x00591293#32, 0x005982b3#32, 0x0182b503#32, 0x00002ab7#32,
  0xa4aab023#32, 0x00070a37#32, 0x060a8b13#32, 0xfe000313#32, 0x00194293#32,
  0x00529293#32, 0x005a02b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x00ab3023#32, 0x00bb3423#32, 0x00cb3823#32, 0x00195913#32, 0x006b0b33#32,
  0x00604c63#32, 0xfd5b18e3#32, 0x00098a13#32, 0x00003b37#32, 0x0a0b0b13#32,
  0x02000313#32, 0xfb791ee3#32, 0x4640106f#32
]
theorem fOpen_len : fOpenCode.length=38:=rfl
theorem fOpen_fits : fOpenCode.length ≤ 38:=by decide
namespace RvsFOpenP
private theorem vt_node {s : MachineState} {heap : Word} {x : VT} {i : Nat}
    (h : VTAt s heap x i) : NodeAt s (heap+w (32*i)) x.val:=by
  cases x <;> exact h.1
private theorem route_succ (n j : Nat) : route (n+1) j=j.testBit n :: route n j:=by
  unfold route;rw [List.range_succ,List.reverse_append,List.map_append];rfl
private theorem route_tail (n j : Nat) : route (n+1) j=route n (j / 2) ++ [j.testBit 0]:=by
  unfold route
  rw [List.range_succ_eq_map,List.reverse_cons,List.map_append,← List.map_reverse,
    List.map_map,List.map_singleton]
  congr 1
  exact List.map_congr_left fun i _ => by
    rw [Function.comp_apply,Nat.succ_eq_add_one,Nat.testBit_succ]
private theorem half (j n : Nat) :
    j / 2 ^ n=2*(j / 2 ^ (n+1))+(if j.testBit n then 1 else 0):=by
  rw [pow_succ,← Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega
private theorem flip (m : Nat) : (2*m) ^^^ 1=2*m+1 /\ (2*m+1) ^^^ 1=2*m:=by
  have a : (2*m ^^^ 1) / 2=m:=by rw [Nat.xor_div_two];simp
  have b : ((2*m+1) ^^^ 1) / 2=m:=by rw [Nat.xor_div_two];simp;omega
  have c : (2*m ^^^ 1) % 2=1:=by rw [Nat.xor_mod_two_eq];omega
  have d : ((2*m+1) ^^^ 1) % 2=0:=by rw [Nat.xor_mod_two_eq];omega
  omega
private theorem eighth_route (u o e : Nat) (he : e < 8) :
    route (u+3) (8*(2 ^ u+o)+e)=route u o ++ route 3 e:=by
  have htop : route u (2 ^ u+o)=route u o:=by
    unfold route
    apply List.map_congr_left
    intro i hi
    exact Nat.testBit_two_pow_add_gt (List.mem_range.mp (List.mem_reverse.mp hi)) _
  rw [route_tail (n:=u+2),route_tail (n:=u+1),route_tail (n:=u),
    route_tail (n:=2),route_tail (n:=1),route_tail (n:=0)]
  rw [show (8*(2 ^ u+o)+e) / 2 / 2 / 2=2 ^ u+o by omega,htop]
  simp only [show route 0 (e / 2 / 2 / 2)=[] from rfl,List.nil_append,List.append_assoc,
    Nat.testBit_zero,
    show (8*(2 ^ u+o)+e) % 2=e % 2 by omega,
    show (8*(2 ^ u+o)+e) / 2 % 2=e / 2 % 2 by omega,
    show (8*(2 ^ u+o)+e) / 2 / 2 % 2=e / 2 / 2 % 2 by omega]
private def siblingAt (s : MachineState) (heap : Word) (k i : Nat) (v m : Node) : Prop :=
  if k < 3 then NodeAt s (w (0x70000+32*i)) m
  else NodeAt s (heap+w (32*i)) v
private theorem sibling_at {s : MachineState} {heap : Word} {n i : Nat} {x : VT}
    (a : VTAt s heap x i) (m : MidAt s x n i) :
    siblingAt s heap n i x.val x.mid:=by
  unfold siblingAt
  split
  · cases x with
    | low => exact m
    | up => exact m.1 (by omega)
  · exact vt_node a
private structure Opens (s : MachineState) (heap : Word) (n j : Nat)
    (o : List Node × Nat) (ms : List Node) : Prop where
  nonce : s.getMem (heap+w (32*j+24))=w o.2
  pathLen : o.1.length=n
  savedLen : ms.length=n
  sib : ∀ k < n,siblingAt s heap k (j / 2 ^ k ^^^ 1) (o.1.getD k 0) (ms.getD k 0)
private theorem Opens.snoc {s : MachineState} {heap : Word} {n j : Nat}
    {o : List Node × Nat} {ms : List Node} {z m : Node}
    (h : Opens s heap n j o ms) (hz : siblingAt s heap n (j / 2 ^ n ^^^ 1) z m) :
    Opens s heap (n+1) j (o.1 ++ [z],o.2) (ms ++ [m]):=by
  refine ⟨h.nonce,by simp [h.pathLen],by simp [h.savedLen],fun k hk => ?_⟩
  have push (xs : List Node) (a : Node) (hl : xs.length=n) :
      (xs ++ [a]).getD k 0=if k < n then xs.getD k 0 else a:=by
    by_cases h' : k < n
    · rw [if_pos h',List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)];rfl
    · rw [if_neg h',List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
        show k - xs.length=0 by omega];rfl
  dsimp only
  rw [push _ _ h.pathLen,push _ _ h.savedLen]
  by_cases h' : k < n
  · simpa only [if_pos h'] using h.sib k h'
  · obtain rfl : k=n:=by omega
    simpa only [if_neg (lt_irrefl k)] using hz
private theorem opens_step {s : MachineState} {heap : Word} {n j : Nat} {x y : VT}
    (h1 : VTAt s heap x (2*(j / 2 ^ (n+1))))
    (h2 : VTAt s heap y (2*(j / 2 ^ (n+1))+1))
    (m1 : MidAt s x n (2*(j / 2 ^ (n+1))))
    (m2 : MidAt s y n (2*(j / 2 ^ (n+1))+1))
    (ix : j / 2 ^ n=2*(j / 2 ^ (n+1)) ->
      Opens s heap n j (x.path (route n j)) (x.openings (route n j)))
    (iy : j / 2 ^ n=2*(j / 2 ^ (n+1))+1 ->
      Opens s heap n j (y.path (route n j)) (y.openings (route n j))) :
    let l:=if j.testBit n then y else x
    let r:=if j.testBit n then x else y
    Opens s heap (n+1) j ((l.path (route n j)).1 ++ [r.val],(l.path (route n j)).2)
      (l.openings (route n j) ++ [r.mid]):=by
  have e:=half j n
  have f:=flip (j / 2 ^ (n+1))
  dsimp only
  by_cases hb : j.testBit n=true
  · rw [if_pos hb] at e
    simp only [if_pos hb]
    exact (iy e).snoc (by rw [e,f.2];exact sibling_at h1 m1)
  · rw [if_neg hb,Nat.add_zero] at e
    simp only [if_neg hb]
    exact (ix e).snoc (by rw [e,f.1];exact sibling_at h2 m2)
private theorem opens_vt {s : MachineState} {heap : Word} {j : Nat} :
    ∀ {n : Nat} {t : Tr} {x : VT},FFit n t x ->
      VTAt s heap x (j / 2 ^ n) -> MidAt s x n (j / 2 ^ n) ->
      Opens s heap n j (x.path (route n j)) (x.openings (route n j)):=by
  intro n
  induction n with
  | zero =>
    intro t x hx h _
    cases t <;> cases x <;> simp only [FFit] at hx
    exact ⟨by have:=h.2;rw [pow_zero,Nat.div_one] at this;exact this,
      rfl,rfl,fun _ hk => by omega⟩
  | succ n ih =>
    intro t x hx h m
    cases t <;> cases x <;> simp only [FFit] at hx
    rw [route_succ,VT.path,VT.openings]
    exact opens_step h.2.1 h.2.2 m.2.1 m.2.2
      (fun e => ih hx.2.1 (by rw [e];exact h.2.1) (by rw [e];exact m.2.1))
      (fun e => ih hx.2.2 (by rw [e];exact h.2.2) (by rw [e];exact m.2.2))
private def eighthIdx (gd : PairedVerify.Item) : Nat :=
  8*(gd.pos.U+gd.owner 0)+gd.ch.leaf 0 / 2
private theorem eighth_bounds (gd : PairedVerify.Item) :
    eighthIdx gd / 8=gd.pos.U+gd.owner 0 /\ eighthIdx gd < 1024 /\
    eighthIdx gd / 2 ^ (gd.pos.uLog+3)=1 /\ gd.ch.leaf 0 < 16 /\
    gd.owner 0 < gd.pos.U:=by
  have ho : gd.owner 0 < gd.pos.U:=Mid.Sign.owner_lt gd (by decide : 0 < 15)
  have hl : gd.ch.leaf 0 < 16:=by
    rw [CodeW.Choice.leaf,dif_pos (by decide : 0 < 15)]
    exact (gd.ch.lf ⟨0,by decide⟩).isLt
  unfold eighthIdx HTPos.U at *
  rcases FtsSignP.uLog_mem gd.pos with h | h | h <;> rw [h] at ho ⊢ <;> omega
private theorem opens_pair {s : MachineState} {heap : Word} (gd : PairedVerify.Item) {p : VT × VT}
    (h : PairFAt s heap gd.pos.uLog p) (g : Node) (eds : List Node) :
    let j:=eighthIdx gd
    let f:=openFts (PairedVerify.old gd) p g eds
    s.getMem (heap+w (32*j+24))=w f.nonce /\
    NodeAt s (w (0x70000+32*(j / 4 ^^^ 1))) (f.edges.getD 0 0) /\
    NodeAt s (w (0x70000+32*(j / 2 ^^^ 1))) (f.edges.getD 1 0) /\
    NodeAt s (w (0x70000+32*(j ^^^ 1))) (f.edges.getD 2 0) /\
    (∀ k < gd.pos.uLog,
      NodeAt s (heap+w (32*(j / 8 / 2 ^ k ^^^ 1))) (f.path.getD k 0)):=by
  let j:=eighthIdx gd
  obtain ⟨_,_,hj,hl,_⟩:=eighth_bounds gd
  change j / 2 ^ (gd.pos.uLog+3)=1 at hj
  have hh:=h.fit
  cases ht : ftsShape gd.pos.uLog with
  | tip => rw [ht] at hh;exact hh.elim
  | join _ _ a b =>
    rw [ht] at hh
    have hu:=FtsSignP.uLog_mem gd.pos
    have hs:=opens_step (n:=gd.pos.uLog+2) (j:=j) (s:=s) (heap:=heap)
      (x:=p.1) (y:=p.2)
      (by rw [hj];exact h.left) (by rw [hj];exact h.right)
      (by rw [hj];exact h.mids.1) (by rw [hj];exact h.mids.2)
      (fun e => opens_vt hh.1 (by rw [e,hj];exact h.left) (by rw [e,hj];exact h.mids.1))
      (fun e => opens_vt hh.2 (by rw [e,hj];exact h.right) (by rw [e,hj];exact h.mids.2))
    dsimp only [openFts,PairedVerify.old,GoodDigest.owner]
    rw [← eighth_route gd.pos.uLog (CodeW.owner gd.pos.U gd.ch 0) (gd.ch.leaf 0 / 2) (by omega),
      show 8*(2 ^ gd.pos.uLog+CodeW.owner gd.pos.U gd.ch 0)+gd.ch.leaf 0 / 2=j from rfl,
      route_succ (gd.pos.uLog+2),openPair]
    dsimp only at hs ⊢
    have hlen:=hs.savedLen
    rw [List.length_append,List.length_singleton] at hlen
    have s0:=hs.sib 0 (by omega)
    have s1:=hs.sib 1 (by omega)
    have s2:=hs.sib 2 (by omega)
    simp only [siblingAt,
      if_pos (by decide : 0 < 3),if_pos (by decide : 1 < 3),if_pos (by decide : 2 < 3),
      pow_zero,Nat.div_one,pow_one,show (2 : Nat) ^ 2=4 from rfl,
      List.getD_eq_getElem?_getD] at s0 s1 s2
    rw [List.getElem?_append_left (by omega)] at s0 s1 s2
    refine ⟨hs.nonce,s2,s1,s0,fun k hk => ?_⟩
    have he:=hs.sib (3+k) (by omega)
    rw [siblingAt,if_neg (by omega),pow_add,← Nat.div_div_eq_div_mul] at he
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
    exact he
private abbrev pcAt (i : Nat) : Word:=0x1c48#64+w (4*i)
private abbrev seg (i n : Nat) : List (BitVec 32):=(fOpenCode.drop i).take n
private theorem fOpenCode_len : fOpenCode.length=38:=rfl
shrincs_block bIdx     :=symRun {} (seg  0 10) (pcAt  0) 10
shrincs_block bNonce   :=symRun {} (seg 10  9) (pcAt 10)  9
shrincs_block bCopy    :=symRun {} (seg 19 11) (pcAt 19) 11
shrincs_block bChkSign :=symRun {} (seg 30  1) (pcAt 30)  1
shrincs_block bMidBr   :=symRun {} (seg 31  1) (pcAt 31)  1
shrincs_block bPathInit:=symRun {} (seg 32  4) (pcAt 32)  4
shrincs_block bPathBr  :=symRun {} (seg 36  1) (pcAt 36)  1
shrincs_block bExit    :=symRun {} (seg 37  1) (pcAt 37)  1
private theorem valid8 {n : Nat} (h8 : n % 8=0) (hle : n+8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 n) 8=true:=by
  have hlt : n < 2 ^ 64:=by unfold MEMORY_BYTES at hle;omega
  simp [accessValid,rangeValid,bv_ofNat_toNat_of_lt hlt,h8,hle]
private theorem nodeAt_same {s t : MachineState} {a : Word} {nd : Node}
    (hm : ∀ x,t.getMem x=s.getMem x) (h : NodeAt s a nd) : NodeAt t a nd :=
  ⟨(hm _).trans h.1,(hm _).trans h.2.1,(hm _).trans h.2.2⟩
private theorem idx_arith (i : Nat) (hi : i < 1024) :
    (w i ^^^ 1#64) <<< 5=w (32*(i ^^^ 1)) /\
    w i >>> 1=w (i / 2) /\ i ^^^ 1 < 1024:=by
  have hb : i ^^^ 1 < 1024:=by
    have hdiv : (i ^^^ 1) / 2=i / 2 ^^^ 1 / 2:=Nat.xor_div_two
    simp only [show 1 / 2=(0 : Nat) from rfl,Nat.xor_zero] at hdiv
    omega
  refine ⟨?_,?_,hb⟩
  · rw [show (w i ^^^ 1#64)=w (i ^^^ 1) from by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_xor,bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)],
        bv_shl_ofNat_eq _ 5 (by decide) (by omega),Nat.mul_comm]
    rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega),Nat.shiftRight_eq_div_pow]
private theorem sto3 {s t : MachineState} {a : Nat} {x y z : Word} (ha : a+24 < 2 ^ 64)
    (h : ∀ b,t.getMem b =
      if b=w a+16#64 then z
      else if b=w a+8#64 then y
      else if b=w a then x else s.getMem b) :
    t.getMem (w a)=x /\ t.getMem (w a+8#64)=y /\ t.getMem (w a+16#64)=z /\
      MemEqOutside [(a,a+32)] s t:=by
  have e8 : w a+8#64=w (a+8):=bv_ofNat_add a 8
  have e16 : w a+16#64=w (a+16):=bv_ofNat_add a 16
  rw [e8,e16] at h ⊢
  have ne : ∀ i j,i < 2 ^ 64 -> j < 2 ^ 64 -> i ≠ j -> w i ≠ w j:=fun i j hi hj hn c => hn (by
    have:=congrArg BitVec.toNat c
    rwa [bv_ofNat_toNat_of_lt hi,bv_ofNat_toNat_of_lt hj] at this)
  refine ⟨?_,?_,?_,fun b hb => ?_⟩
  · rw [h,if_neg (ne _ _ (by omega) (by omega) (by omega)),
      if_neg (ne _ _ (by omega) (by omega) (by omega)),if_pos rfl]
  · rw [h,if_neg (ne _ _ (by omega) (by omega) (by omega)),if_pos rfl]
  · rw [h,if_pos rfl]
  · have hb:=hb _ List.mem_cons_self
    have n0 : b ≠ w a:=fun c => by
      rw [c,bv_ofNat_toNat_of_lt (by omega)] at hb;simp only at hb;omega
    have ne' : ∀ i,i ≤ 16 -> b ≠ w (a+i):=fun i hi c => by
      rw [c,bv_ofNat_toNat_of_lt (by omega)] at hb;simp only at hb;omega
    rw [h,if_neg (ne' 16 (by omega)),if_neg (ne' 8 (by omega)),if_neg n0]
private theorem runIdx {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {gd : PairedVerify.Item} (hpc : s.pc=0x1c48#64) (hdig : Mid.DigMem s gd) :
    ∃ t,Steps im s 10 10 t /\ t.pc=pcAt 10 /\ t.getReg .x18=w (eighthIdx gd) /\
      t.getReg .x23=1#64 /\ ∀ a,t.getMem a=s.getMem a:=by
  have sub:=CodeAt.sub hc 0 10 (by rw [fOpenCode_len];decide)
  have st:=symRun_sound bIdx sub s hpc trivial
  have hown : s.getMem 0x1110#64=w (gd.owner 0):=hdig.own0
  have hu : s.getMem 0x1118#64=w gd.pos.uLog:=hdig.uLog
  have hlf : s.getMem 0x1400#64=w (gd.ch.leaf 0):=hdig.leaves 0 (by decide)
  obtain ⟨_,hlt,_,hlfLt,hownLt⟩:=eighth_bounds gd
  have huMem:=FtsSignP.uLog_mem gd.pos
  have hpow : (1#64 : Word) <<< (w gd.pos.uLog).toNat=w gd.pos.U:=by
    rw [bv_ofNat_toNat_of_lt (by omega),bv_shl_ofNat_eq 1 gd.pos.uLog (by omega) (by
      rcases huMem with h | h | h <;> rw [h] <;> decide)]
    simp [HTPos.U]
  have hsum : w gd.pos.U+w (gd.owner 0)=w (gd.pos.U+gd.owner 0):=bv_ofNat_add _ _
  have hsh3 : w (gd.pos.U+gd.owner 0) <<< 3=w (8*(gd.pos.U+gd.owner 0)):=by
    rw [bv_shl_ofNat_eq _ 3 (by decide) (by
      unfold HTPos.U at *;rcases huMem with h | h | h <;> rw [h] at hownLt ⊢ <;> omega),
      Nat.mul_comm]
    rfl
  have hshr1 : w (gd.ch.leaf 0) >>> 1=w (gd.ch.leaf 0 / 2):=by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega),Nat.shiftRight_eq_div_pow]
  refine ⟨_,st,rfl,?_,rfl,fun _ => rfl⟩
  change (((1#64 <<< ((s.getMem 0x1118#64).toNat % 64))+s.getMem 0x1110#64) <<< 3) +
      (s.getMem 0x1400#64 >>> 1)=w (eighthIdx gd)
  rw [hown,hu,hlf]
  have hmod : (w gd.pos.uLog).toNat % 64=(w gd.pos.uLog).toNat :=
    Nat.mod_eq_of_lt (by rw [bv_ofNat_toNat_of_lt (by omega)];omega)
  rw [hmod,hpow,hsum,hsh3,hshr1,bv_ofNat_add]
  rfl
private theorem runNonce {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {j n : Nat} (hpc : s.pc=pcAt 10) (hj : j < 1024)
    (h18 : s.getReg .x18=w j) (h23 : s.getReg .x23=1#64)
    (hnc : s.getMem (0x60000#64+w (32*j+24))=w n) :
    ∃ t,Steps im s 9 9 t /\ t.pc=pcAt 19 /\
      t.getReg .x18=w j /\ t.getReg .x19=0x60000#64 /\ t.getReg .x20=0x70000#64 /\
      t.getReg .x21=0x2000#64 /\ t.getReg .x22=0x2060#64 /\ t.getReg .x23=1#64 /\
      t.getReg .x6=0xffffffffffffffe0#64 /\
      MemEqOutside [(0x1a40,0x1a48)] s t /\ NonceAt t 4 n:=by
  have sub:=CodeAt.sub hc 10 9 (by rw [fOpenCode_len];decide)
  have haddr : s.getReg .x18 <<< 5+0x60018#64=0x60000#64+w (32*j+24):=by
    rw [h18,bv_shl_ofNat_eq j 5 (by decide) (by omega),
      show (0x60018#64 : Word)=w 0x60018 from rfl,
      show (0x60000#64 : Word)=w 0x60000 from rfl,
      bv_ofNat_add,bv_ofNat_add]
    congr 1;omega
  have hok : bNonce.res.obligs s:=by
    simp only [Result.obligs,bNonce.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (s.getReg .x18 <<< 5+0x60018#64) 8=true
    rw [haddr,show (0x60000#64 : Word)=w 0x60000 from rfl,bv_ofNat_add]
    refine valid8 ?_ ?_ <;> (try unfold MEMORY_BYTES) <;> omega
  have st:=symRun_sound bNonce sub s hpc hok
  have hmem : ∀ a,(bNonce.res.toState s).getMem a =
      if a=0x1a40#64 then w n else s.getMem a:=fun a => by
    simp only [Result.toState,SymState.toState_getMem,bNonce.res,memEval,Addr.eval,E.eval,
      BinOp.eval]
    change (if a=0x1a40#64 then s.getMem (s.getReg .x18 <<< 5+0x60018#64)
      else s.getMem a)=_
    rw [haddr,hnc]
  refine ⟨_,st,rfl,h18,rfl,rfl,rfl,rfl,h23,rfl,fun a ha => ?_,?_⟩
  · rw [hmem,if_neg]
    rintro rfl
    have:=ha _ List.mem_cons_self
    simp at this
  · change (bNonce.res.toState s).getMem 0x1a40#64=w n
    rw [hmem,if_pos rfl]
private theorem runCopy {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {base dst i : Nat} {step : Word} {nd : Node}
    (hbase : base=0x70000 \/ base=0x60000) (hi : i < 1024)
    (hdst8 : dst % 8=0) (hdstHi : dst+32 ≤ MEMORY_BYTES)
    (hpc : s.pc=pcAt 19) (h18 : s.getReg .x18=w i)
    (h20 : s.getReg .x20=w base) (h22 : s.getReg .x22=w dst) (h6 : s.getReg .x6=step)
    (hnd : NodeAt s (w (base+32*(i ^^^ 1))) nd) :
    ∃ t,Steps im s 11 11 t /\ t.pc=pcAt 30 /\
      t.getReg .x18=w (i / 2) /\ t.getReg .x22=w dst+step /\
      RegsPreserved [.x5,.x10,.x11,.x12,.x18,.x22] s t /\
      MemEqOutside [(dst,dst+32)] s t /\ NodeAt t (w dst) nd:=by
  have sub:=CodeAt.sub hc 19 11 (by rw [fOpenCode_len];decide)
  obtain ⟨e1,e2,hb⟩:=idx_arith i hi
  have hsrc : s.getReg .x20+(s.getReg .x18 ^^^ 1#64) <<< 5=w (base+32*(i ^^^ 1)):=by
    rw [h20,h18,e1]; exact bv_ofNat_add base _
  have hok : bCopy.res.obligs s:=by
    simp only [Result.obligs,bCopy.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (5#64 : Word).toNat % 64=5 from rfl,BitVec.add_zero,hsrc,h22,
      bv_ofNat_add _ 8,bv_ofNat_add _ 16]
    exact ⟨valid8 (by omega) (by unfold MEMORY_BYTES at hdstHi ⊢; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES at hdstHi ⊢; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES at hdstHi ⊢; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES; omega),
      valid8 (by omega) (by unfold MEMORY_BYTES; omega)⟩
  have hdstLt : dst+24 < 2 ^ 64:=by unfold MEMORY_BYTES at hdstHi;omega
  have hst:=sto3 (s:=s) (t:=bCopy.res.toState s) (a:=dst)
    (x:=nodeLo0 nd) (y:=nodeLo1 nd) (z:=BitVec.ofNat 64 (nodeHiBit nd)) hdstLt (fun b => by
      simp only [Result.toState,SymState.toState_getMem,bCopy.res,memEval,Addr.eval,E.eval,BinOp.eval,
        show (5#64 : Word).toNat % 64=5 from rfl,BitVec.add_zero,h22,hsrc,hnd.1,hnd.2.1,hnd.2.2])
  refine ⟨_,symRun_sound bCopy sub s hpc hok,rfl,?_,?_,
    SymState.regsPreserved rfl s _,hst.2.2.2,hst.1,hst.2.1,hst.2.2.1⟩
  · change s.getReg .x18 >>> 1=_; rw [h18,e2]
  · change s.getReg .x22+s.getReg .x6=_; rw [h22,h6]
private theorem runMidStep {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {i a : Nat} {nd : Node}
    (hi : i < 1024) (ha : a=0x2060 \/ a=0x2040 \/ a=0x2020)
    (hpc : s.pc=pcAt 19) (h18 : s.getReg .x18=w i)
    (h20 : s.getReg .x20=0x70000#64) (h21 : s.getReg .x21=0x2000#64)
    (h22 : s.getReg .x22=w a) (h6 : s.getReg .x6=0xffffffffffffffe0#64)
    (hnd : NodeAt s (w (0x70000+32*(i ^^^ 1))) nd) :
    ∃ t,Steps im s 13 13 t /\
      t.pc=(if a=0x2020 then pcAt 32 else pcAt 19) /\
      t.getReg .x18=w (i / 2) /\ t.getReg .x22=w (a - 32) /\
      RegsPreserved [.x5,.x10,.x11,.x12,.x18,.x22] s t /\
      MemEqOutside [(a,a+32)] s t /\ NodeAt t (w a) nd:=by
  obtain ⟨u1,s1,p1,u1_18,u1_22,r1,m1,n1⟩ :=
    runCopy hc (Or.inl rfl) hi (by omega) (by unfold MEMORY_BYTES;omega) hpc h18 h20 h22 h6 hnd
  have haSub : w a+0xffffffffffffffe0#64=w (a - 32):=by rcases ha with rfl | rfl | rfl <;> decide
  rw [haSub] at u1_22
  have u1_6 : u1.getReg .x6=0xffffffffffffffe0#64:=(r1 .x6 (by decide)).trans h6
  have u1_21 : u1.getReg .x21=0x2000#64:=(r1 .x21 (by decide)).trans h21
  have subS:=CodeAt.sub hc 30 1 (by rw [fOpenCode_len];decide)
  have s2:=symRun_sound bChkSign subS u1 p1 trivial
  let u2:=bChkSign.res.toState u1
  have p2 : u2.pc=pcAt 31:=by
    change (if (0#64 : Word).slt (u1.getReg .x6) then pcAt 36 else pcAt 31)=pcAt 31
    rw [u1_6]; decide
  have r2 : RegsPreserved [] u1 u2:=SymState.regsPreserved rfl u1 _
  have m2 : ∀ q,u2.getMem q=u1.getMem q:=SymState.memEq_of_nil rfl u1 _
  have subB:=CodeAt.sub hc 31 1 (by rw [fOpenCode_len];decide)
  have s3:=symRun_sound bMidBr subB u2 p2 trivial
  let t:=bMidBr.res.toState u2
  have r3 : RegsPreserved [] u2 t:=SymState.regsPreserved rfl u2 _
  have m3 : ∀ q,t.getMem q=u1.getMem q:=fun q => (SymState.memEq_of_nil rfl u2 _ q).trans (m2 q)
  have pt : t.pc=(if a=0x2020 then pcAt 32 else pcAt 19):=by
    change (if u2.getReg .x22 != u2.getReg .x21 then pcAt 19 else pcAt 32)=_
    rw [r2 .x22 (by decide),r2 .x21 (by decide),u1_22,u1_21]
    rcases ha with rfl | rfl | rfl <;> decide
  refine ⟨t,(s1.trans s2).trans s3,pt,
    (r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans u1_18),
    (r3 .x22 (by decide)).trans ((r2 .x22 (by decide)).trans u1_22),
    fun reg hreg => (r3 reg List.not_mem_nil).trans ((r2 reg List.not_mem_nil).trans (r1 reg hreg)),
    fun q hq => (m3 q).trans (m1 q hq),nodeAt_same m3 n1⟩
private theorem runMid3 {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {j : Nat} {m2 m1 m0 : Node}
    (hj : j < 1024) (hpc : s.pc=pcAt 19) (h18 : s.getReg .x18=w j)
    (h19 : s.getReg .x19=0x60000#64) (h20 : s.getReg .x20=0x70000#64)
    (h21 : s.getReg .x21=0x2000#64) (h22 : s.getReg .x22=0x2060#64)
    (h23 : s.getReg .x23=1#64) (h6 : s.getReg .x6=0xffffffffffffffe0#64)
    (hm2 : NodeAt s (w (0x70000+32*(j ^^^ 1))) m2)
    (hm1 : NodeAt s (w (0x70000+32*(j / 2 ^^^ 1))) m1)
    (hm0 : NodeAt s (w (0x70000+32*(j / 4 ^^^ 1))) m0) :
    ∃ t,Steps im s 39 39 t /\ t.pc=pcAt 32 /\
      t.getReg .x18=w (j / 8) /\ t.getReg .x19=0x60000#64 /\ t.getReg .x23=1#64 /\
      MemEqOutside [(slotA 1,slotA 4)] s t /\
      NodeAt t (w (slotA 1)) m0 /\ NodeAt t (w (slotA 2)) m1 /\ NodeAt t (w (slotA 3)) m2:=by
  obtain ⟨s1,st1,p1,a18,a22,r1,f1,n3⟩ :=
    runMidStep hc hj (Or.inl rfl) hpc h18 h20 h21 h22 h6 hm2
  rw [if_neg (by decide)] at p1
  have b1:=(idx_arith (j / 2) (by omega)).2.2
  have b2:=(idx_arith (j / 4) (by omega)).2.2
  have hm1' : NodeAt s1 (w (0x70000+32*(j / 2 ^^^ 1))) m1 :=
    FtsSignP.node_frame f1 (by omega) (by simp;omega) hm1
  have hm0' : NodeAt s1 (w (0x70000+32*(j / 4 ^^^ 1))) m0 :=
    FtsSignP.node_frame f1 (by omega) (by simp;omega) hm0
  obtain ⟨s2,st2,p2,b18,b22,r2,f2,n2⟩ :=
    runMidStep hc (by omega) (Or.inr (Or.inl rfl)) p1 a18
      ((r1 .x20 (by decide)).trans h20) ((r1 .x21 (by decide)).trans h21) a22
      ((r1 .x6 (by decide)).trans h6) hm1'
  rw [if_neg (by decide)] at p2
  have hm0'' : NodeAt s2 (w (0x70000+32*(j / 4 ^^^ 1))) m0 :=
    FtsSignP.node_frame f2 (by omega) (by simp;omega) hm0'
  rw [Nat.div_div_eq_div_mul] at b18
  obtain ⟨s3,st3,p3,c18,_,r3,f3,n1⟩ :=
    runMidStep hc (by omega) (Or.inr (Or.inr rfl)) p2 b18
      ((r2 .x20 (by decide)).trans ((r1 .x20 (by decide)).trans h20))
      ((r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)) b22
      ((r2 .x6 (by decide)).trans ((r1 .x6 (by decide)).trans h6)) hm0''
  rw [if_pos rfl] at p3
  rw [Nat.div_div_eq_div_mul] at c18
  refine ⟨s3,(st1.trans st2).trans st3,p3,c18,
    (r3 .x19 (by decide)).trans ((r2 .x19 (by decide)).trans ((r1 .x19 (by decide)).trans h19)),
    (r3 .x23 (by decide)).trans ((r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans h23)),
    ?_,n1,
    FtsSignP.node_frame f3 (by decide) (by simp [slotA]) n2,
    FtsSignP.node_frame f3 (by decide) (by simp [slotA])
      (FtsSignP.node_frame f2 (by decide) (by simp [slotA]) n3)⟩
  refine ((FtsSignP.frame_sub f1 ?_).trans (FtsSignP.frame_sub f2 ?_)).trans
    (FtsSignP.frame_sub f3 ?_) <;>
    (intro a ha;simp only [List.forall_mem_singleton,slotA] at ha ⊢;omega)
private theorem runPathInit {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {j : Nat} (hpc : s.pc=pcAt 32)
    (h18 : s.getReg .x18=w j) (h19 : s.getReg .x19=0x60000#64) (h23 : s.getReg .x23=1#64)
    (hj_gt : 1 < j) (hj_lt : j < 1024) :
    ∃ t,Steps im s 5 5 t /\ t.pc=pcAt 19 /\
      t.getReg .x18=w j /\ t.getReg .x20=0x60000#64 /\
      t.getReg .x22=w (mnodeA 0) /\ t.getReg .x23=1#64 /\ t.getReg .x6=32#64 /\
      ∀ a,t.getMem a=s.getMem a:=by
  have sub1:=CodeAt.sub hc 32 4 (by rw [fOpenCode_len];decide)
  have s1:=symRun_sound bPathInit sub1 s hpc trivial
  let u1:=bPathInit.res.toState s
  have r1 : RegsPreserved [.x6,.x20,.x22] s u1:=SymState.regsPreserved rfl s _
  have m1 : ∀ a,u1.getMem a=s.getMem a:=SymState.memEq_of_nil rfl s _
  have u1_18 : u1.getReg .x18=w j:=(r1 .x18 (by decide)).trans h18
  have u1_20 : u1.getReg .x20=0x60000#64:=by
    simp only [u1,Result.toState_getReg,bPathInit.res,RegFile.get,E.eval,h19]
  have u1_22 : u1.getReg .x22=w (mnodeA 0):=rfl
  have u1_23 : u1.getReg .x23=1#64:=(r1 .x23 (by decide)).trans h23
  have u1_6 : u1.getReg .x6=32#64:=rfl
  have sub2:=CodeAt.sub hc 36 1 (by rw [fOpenCode_len];decide)
  have s2:=symRun_sound bPathBr sub2 u1 rfl trivial
  let t:=bPathBr.res.toState u1
  have r2 : RegsPreserved [] u1 t:=SymState.regsPreserved rfl u1 _
  have m2 : ∀ a,t.getMem a=s.getMem a:=fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (m1 a)
  have hne : w j != 1#64:=by
    rw [bne_iff_ne]; intro c
    have:=congrArg BitVec.toNat c
    rw [bv_ofNat_toNat_of_lt (by omega),show (1#64 : Word).toNat=1 from rfl] at this
    omega
  have pt : t.pc=pcAt 19:=by
    change (if u1.getReg .x18 != u1.getReg .x23 then pcAt 19 else pcAt 37)=pcAt 19
    rw [u1_18,u1_23,if_pos hne]
  exact ⟨t,s1.trans s2,pt,(r2 .x18 (by decide)).trans u1_18,(r2 .x20 (by decide)).trans u1_20,
    (r2 .x22 (by decide)).trans u1_22,(r2 .x23 (by decide)).trans u1_23,
    (r2 .x6 (by decide)).trans u1_6,m2⟩
private theorem runPathStep {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {i k : Nat} {nd : Node}
    (hi : i < 128) (hk : k < 6)
    (hpc : s.pc=pcAt 19) (h18 : s.getReg .x18=w i)
    (h20 : s.getReg .x20=0x60000#64) (h22 : s.getReg .x22=w (mnodeA k))
    (h23 : s.getReg .x23=1#64) (h6 : s.getReg .x6=32#64)
    (hnd : NodeAt s (w (0x60000+32*(i ^^^ 1))) nd) :
    ∃ t,Steps im s 13 13 t /\
      t.pc=(if i / 2 ≠ 1 then pcAt 19 else pcAt 37) /\
      t.getReg .x18=w (i / 2) /\ t.getReg .x22=w (mnodeA (k+1)) /\
      RegsPreserved [.x5,.x10,.x11,.x12,.x18,.x22] s t /\
      MemEqOutside [(mnodeA k,mnodeA (k+1))] s t /\ NodeAt t (w (mnodeA k)) nd:=by
  have hM : mnodeA k+32=mnodeA (k+1) /\ mnodeA k % 8=0 /\ mnodeA k+32 ≤ MEMORY_BYTES:=by
    unfold mnodeA MEMORY_BYTES;omega
  obtain ⟨u1,s1,p1,u1_18,u1_22,r1,m1,n1⟩ :=
    runCopy hc (Or.inr rfl) (by omega) hM.2.1 hM.2.2 hpc h18 h20 h22 h6 hnd
  rw [bv_ofNat_add _ 32,hM.1] at u1_22
  have u1_6 : u1.getReg .x6=32#64:=(r1 .x6 (by decide)).trans h6
  have u1_23 : u1.getReg .x23=1#64:=(r1 .x23 (by decide)).trans h23
  have subS:=CodeAt.sub hc 30 1 (by rw [fOpenCode_len];decide)
  have s2:=symRun_sound bChkSign subS u1 p1 trivial
  let u2:=bChkSign.res.toState u1
  have p2 : u2.pc=pcAt 36:=by
    change (if (0#64 : Word).slt (u1.getReg .x6) then pcAt 36 else pcAt 31)=pcAt 36
    rw [u1_6]; decide
  have r2 : RegsPreserved [] u1 u2:=SymState.regsPreserved rfl u1 _
  have m2 : ∀ q,u2.getMem q=u1.getMem q:=SymState.memEq_of_nil rfl u1 _
  have subB:=CodeAt.sub hc 36 1 (by rw [fOpenCode_len];decide)
  have s3:=symRun_sound bPathBr subB u2 p2 trivial
  let t:=bPathBr.res.toState u2
  have r3 : RegsPreserved [] u2 t:=SymState.regsPreserved rfl u2 _
  have m3 : ∀ q,t.getMem q=u1.getMem q:=fun q => (SymState.memEq_of_nil rfl u2 _ q).trans (m2 q)
  have hne : (w (i / 2) != 1#64)=decide (i / 2 ≠ 1):=by
    have hlt : i / 2 < 2 ^ 64:=by omega
    by_cases h : i / 2=1
    · rw [h];decide
    · rw [decide_eq_true h,bne_iff_ne]
      intro c; have:=congrArg BitVec.toNat c
      rw [bv_ofNat_toNat_of_lt hlt] at this; exact h this
  have pt : t.pc=(if i / 2 ≠ 1 then pcAt 19 else pcAt 37):=by
    change (if u2.getReg .x18 != u2.getReg .x23 then pcAt 19 else pcAt 37)=_
    rw [r2 .x18 (by decide),r2 .x23 (by decide),u1_18,u1_23,hne]
    simp only [decide_eq_true_eq]
  refine ⟨t,(s1.trans s2).trans s3,pt,
    (r3 .x18 (by decide)).trans ((r2 .x18 (by decide)).trans u1_18),
    (r3 .x22 (by decide)).trans ((r2 .x22 (by decide)).trans u1_22),
    fun reg hreg => (r3 reg List.not_mem_nil).trans ((r2 reg List.not_mem_nil).trans (r1 reg hreg)),
    by rw [← hM.1]; exact fun q hq => (m3 q).trans (m1 q hq),nodeAt_same m3 n1⟩
private theorem runPathLoop {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {j u : Nat} (hj : j / 2 ^ u=1) (hu : u ≤ 6) (P : Nat -> Node) :
    ∀ (m k : Nat) (s : MachineState),k+(m+1)=u ->
      s.pc=pcAt 19 -> s.getReg .x18=w (j / 2 ^ k) ->
      s.getReg .x20=0x60000#64 -> s.getReg .x22=w (mnodeA k) -> s.getReg .x23=1#64 ->
      s.getReg .x6=32#64 ->
      (∀ i < u,NodeAt s (0x60000#64+w (32*(j / 2 ^ i ^^^ 1))) (P i)) ->
      ∃ t,Steps im s (13*(m+1)) (13*(m+1)) t /\ t.pc=pcAt 37 /\
        MemEqOutside [(mnodeA k,mnodeA u)] s t /\
        ∀ i,k ≤ i -> i < u -> NodeAt t (w (mnodeA i)) (P i):=by
  have hj2 : j < 128:=by
    have h:=Nat.lt_mul_div_succ j (Nat.two_pow_pos u)
    rw [hj] at h
    have:=Nat.pow_le_pow_right (n:=2) (by decide) hu
    omega
  have hlt : ∀ k,j / 2 ^ k < 128:=fun k => (Nat.div_le_self _ _).trans_lt hj2
  have hdiv : ∀ k,j / 2 ^ k / 2=j / 2 ^ (k+1):=fun k => by
    rw [Nat.div_div_eq_div_mul,← pow_succ]
  intro m
  induction m with
  | zero =>
    intro k s hk hpc h18 h20 h22 h23 h6 hnd
    have hnd0 : NodeAt s (w (0x60000+32*(j / 2 ^ k ^^^ 1))) (P k):=by
      change NodeAt s (BitVec.ofNat 64 (0x60000+32*(j / 2 ^ k ^^^ 1))) (P k); rw [← bv_ofNat_add 0x60000]; exact hnd k (by omega)
    obtain ⟨t,s1,p1,_,_,_,m1,n1⟩ :=
      runPathStep hc (hlt k) (by omega) hpc h18 h20 h22 h23 h6 hnd0
    obtain rfl : u=k+1:=by omega
    rw [hdiv,hj,if_neg (by simp)] at p1
    refine ⟨t,s1,p1,m1,fun i h1 h2 => ?_⟩
    obtain rfl : i=k:=by omega
    exact n1
  | succ m ih =>
    intro k s hk hpc h18 h20 h22 h23 h6 hnd
    have hnd0 : NodeAt s (w (0x60000+32*(j / 2 ^ k ^^^ 1))) (P k):=by
      change NodeAt s (BitVec.ofNat 64 (0x60000+32*(j / 2 ^ k ^^^ 1))) (P k); rw [← bv_ofNat_add 0x60000]; exact hnd k (by omega)
    obtain ⟨t,s1,p1,a18,a22,r1,m1,n1⟩ :=
      runPathStep hc (hlt k) (by omega) hpc h18 h20 h22 h23 h6 hnd0
    have hne : j / 2 ^ k / 2 ≠ 1:=by
      rw [hdiv]
      intro h
      have e : j / 2 ^ u=j / 2 ^ (k+1) / 2 ^ (m+1):=by
        rw [Nat.div_div_eq_div_mul,← pow_add];congr 2;omega
      rw [h,hj,Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at e
      exact absurd e (by decide)
    rw [if_pos hne] at p1
    rw [hdiv] at a18
    have keep : ∀ i < u,NodeAt t (0x60000#64+w (32*(j / 2 ^ i ^^^ 1))) (P i):=fun i hi => by
      have:=(idx_arith _ ((hlt i).trans (by decide : 128 < 1024))).2.2
      have h0:=hnd i hi
      rw [bv_ofNat_add 0x60000] at h0 ⊢
      exact FtsSignP.node_frame m1 (by omega) (by simp [mnodeA];omega) h0
    obtain ⟨v,s2,p2,m2,n2⟩:=ih (k+1) t (by omega) p1 a18
      ((r1 .x20 (by decide)).trans h20) a22 ((r1 .x23 (by decide)).trans h23)
      ((r1 .x6 (by decide)).trans h6) keep
    refine ⟨v,by rw [show 13*(m+1+1)=13+13*(m+1) by omega];exact s1.trans s2,
      p2,?_,fun i h1 h2 => ?_⟩
    · refine (FtsSignP.frame_sub m1 fun n hn => ?_).trans
        (FtsSignP.frame_sub m2 fun n hn => ?_) <;>
      · simp only [List.forall_mem_singleton] at hn ⊢
        unfold mnodeA at *;omega
    · by_cases c : i=k
      · subst c
        exact FtsSignP.node_frame m2 (by unfold mnodeA;omega)
          (by simp [mnodeA];omega) n1
      · exact n2 i (by omega) h2
private theorem runExit {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} (hpc : s.pc=pcAt 37) :
    ∃ t,Steps im s 1 1 t /\ t.pc=0x3140#64 /\ ∀ a,t.getMem a=s.getMem a:=by
  have sub:=CodeAt.sub hc 37 1 (by rw [fOpenCode_len])
  exact ⟨_,symRun_sound bExit sub s hpc trivial,rfl,fun _ => rfl⟩
end RvsFOpenP
theorem fOpen_run {im : Image} (hc : CodeAt im 0x1c48 fOpenCode) : FOpenSpec im:=by
  intro s gd q g es hpc hdig hpair hguard hedges
  set j:=RvsFOpenP.eighthIdx gd
  set f:=openFts (PairedVerify.old gd) q g es
  have huMem:=FtsSignP.uLog_mem gd.pos
  have huB : 4 ≤ gd.pos.uLog /\ gd.pos.uLog ≤ 6:=by rcases huMem with h | h | h <;> omega
  obtain ⟨_,hj,hjdiv,_,_⟩:=RvsFOpenP.eighth_bounds gd
  obtain ⟨hnc,hm2,hm1,hm0,hpaths⟩:=RvsFOpenP.opens_pair gd hpair g es
  obtain ⟨s1,st1,pc1,r18,r23,mem1⟩:=RvsFOpenP.runIdx hc hpc hdig
  have hnc1 : s1.getMem (0x60000#64+w (32*j+24))=w f.nonce :=
    (mem1 _).trans hnc
  obtain ⟨s2,st2,pc2,s2_18,s2_19,s2_20,s2_21,s2_22,s2_23,s2_6,f2,nc2⟩ :=
    RvsFOpenP.runNonce hc pc1 hj r18 r23 hnc1
  have b0:=(RvsFOpenP.idx_arith j hj).2.2
  have b1:=(RvsFOpenP.idx_arith (j / 2) (by omega)).2.2
  have b2:=(RvsFOpenP.idx_arith (j / 4) (by omega)).2.2
  have liftMid : ∀ {idx : Nat} {nd : Node},idx < 1024 ->
      NodeAt s (w (0x70000+32*idx)) nd -> NodeAt s2 (w (0x70000+32*idx)) nd :=
    fun hidx h => FtsSignP.node_frame f2 (by omega) (by simp;omega) (RvsFOpenP.nodeAt_same mem1 h)
  obtain ⟨s3,st3,pc3,s3_18,s3_19,s3_23,f3,e0_3,e1_3,e2_3⟩ :=
    RvsFOpenP.runMid3 hc hj pc2 s2_18 s2_19 s2_20 s2_21 s2_22 s2_23 s2_6
      (liftMid b0 hm0) (liftMid b1 hm1) (liftMid b2 hm2)
  have hj8 : j / 8 / 2 ^ gd.pos.uLog=1:=by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← show (2 : Nat) ^ 3=8 from rfl,← pow_add]
    exact hjdiv
  have hj8_gt : 1 < j / 8:=by
    have hpow : 16 ≤ 2 ^ gd.pos.uLog:=by rcases huMem with h | h | h <;> rw [h] <;> decide
    have hle := Nat.div_mul_le_self (j / 8) (2 ^ gd.pos.uLog)
    rw [hj8, Nat.one_mul] at hle; omega
  obtain ⟨s4,st4,pc4,s4_18,s4_20,s4_22,s4_23,s4_6,mem4⟩ :=
    RvsFOpenP.runPathInit hc pc3 s3_18 s3_19 s3_23 hj8_gt (by omega)
  have hpaths4 : ∀ k < gd.pos.uLog,
      NodeAt s4 (0x60000#64+w (32*(j / 8 / 2 ^ k ^^^ 1))) (f.path.getD k 0):=fun k hk => by
    have hklt : j / 8 / 2 ^ k ^^^ 1 < 1024 :=
      (RvsFOpenP.idx_arith _ (by
        have:=Nat.div_le_self (j / 8) (2 ^ k);omega)).2.2
    have h0 : NodeAt s (BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*(j / 8 / 2 ^ k ^^^ 1)))
        (f.path.getD k 0):=hpaths k hk
    change NodeAt s4 (BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*(j / 8 / 2 ^ k ^^^ 1))) _
    rw [bv_ofNat_add] at h0 ⊢
    exact RvsFOpenP.nodeAt_same mem4
      (FtsSignP.node_frame f3 (by omega) (by simp [slotA];omega)
        (FtsSignP.node_frame f2 (by omega) (by simp;omega) (RvsFOpenP.nodeAt_same mem1 h0)))
  obtain ⟨m,hm⟩ : ∃ m,m+1=gd.pos.uLog:=⟨gd.pos.uLog - 1,by omega⟩
  obtain ⟨s5,st5,pc5,f5,hpath5⟩:=RvsFOpenP.runPathLoop hc hj8 (by omega)
    (fun k => f.path.getD k 0) m 0 s4 (by omega) pc4
    (by rw [pow_zero,Nat.div_one];exact s4_18) s4_20 s4_22 s4_23 s4_6 hpaths4
  rw [hm] at st5
  obtain ⟨t,st6,pct,mem6⟩:=RvsFOpenP.runExit hc pc5
  have hsteps : Steps im s (64+13*gd.pos.uLog) (64+13*gd.pos.uLog) t:=by
    have h:=((((st1.trans st2).trans st3).trans st4).trans st5).trans st6
    simpa only [show 10+9+39+5+13*gd.pos.uLog+1=64+13*gd.pos.uLog by omega]
      using h
  have hframe : MemEqOutside fWrites s t:=by
    intro a ha
    have ha':=ha
    simp only [fWrites,List.forall_mem_cons] at ha'
    rw [mem6,f5 a (by simp [mnodeA] at ha' ⊢;omega),mem4,
      f3 a (by simp [slotA] at ha' ⊢;omega),
      f2 a (by simp at ha' ⊢;omega),mem1]
  have hfts : FtsInMem t (PairedVerify.old gd) f:=by
    refine ⟨?_,?_,?_,?_⟩
    · exact FtsSignP.node_frame hframe (by decide)
        (by simp [fWrites,slotA,mnodeA]) hguard
    · intro i hi
      by_cases hlt3 : i < 3
      · have liftSlot : ∀ {sl : Nat} {nd : Node},sl < 4 ->
            NodeAt s3 (w (slotA sl)) nd -> NodeAt t (w (slotA sl)) nd:=fun hsl h =>
          RvsFOpenP.nodeAt_same mem6 (FtsSignP.node_frame f5 (by unfold slotA;omega)
            (by simp [slotA,mnodeA];omega) (RvsFOpenP.nodeAt_same mem4 h))
        interval_cases i
        · exact liftSlot (by decide) e0_3
        · exact liftSlot (by decide) e1_3
        · exact liftSlot (by decide) e2_3
      · have hge : i - 3 < 43:=by omega
        have heq : f.edges.getD i 0=es.getD (i - 3) 0:=by
          dsimp only [f,openFts,PairedVerify.old,GoodDigest.owner]
          rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by show 3 ≤ i;omega)]
          rfl
        rw [heq,show 1+i=4+(i - 3) by omega]
        exact FtsSignP.node_frame hframe (by unfold slotA;omega)
          (by simp [fWrites,slotA,mnodeA];omega) (hedges (i - 3) hge)
    · intro k hk
      exact RvsFOpenP.nodeAt_same mem6 (hpath5 k (Nat.zero_le _) hk)
    · exact (mem6 _).trans
        ((FtsSignP.getMem_frame (n:=0x1a40) f5 (by decide) (by simp [mnodeA])).trans
          ((mem4 _).trans
            ((FtsSignP.getMem_frame (n:=0x1a40) f3 (by decide) (by simp [slotA])).trans nc2)))
  exact ⟨t,64+13*gd.pos.uLog,64+13*gd.pos.uLog,by omega,by omega,
    hsteps,pct,hframe,hfts⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
