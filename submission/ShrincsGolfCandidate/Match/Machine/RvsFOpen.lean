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
  0x000012b7#32, 0x1102b303#32, 0x1182b383#32, 0x4002b503#32, 0x00100b93#32, 0x007b95b3#32,
  0x006585b3#32, 0x00359593#32, 0x00155513#32, 0x00a58933#32, 0x000609b7#32, 0x00591293#32,
  0x005982b3#32, 0x0182b503#32, 0x00002ab7#32, 0xa4aab023#32, 0x000704b7#32, 0x060a8993#32,
  0xfe000313#32, 0x00395393#32, 0xda5ffaef#32, 0x000604b7#32, 0x000039b7#32, 0x0a098993#32,
  0x02000313#32, 0x00100393#32, 0xd8dffaef#32, 0x48c0106f#32
]
theorem fOpen_len : fOpenCode.length=28:=rfl
theorem fOpen_fits : fOpenCode.length ≤ 28:=by decide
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
private abbrev pcAt (i : Nat) : Word:=0x1c20#64+w (4*i)
private abbrev seg (i n : Nat) : List (BitVec 32):=((Signer.batchInstalled fOpenCode).drop i).take n
private theorem fOpenCode_len : (Signer.batchInstalled fOpenCode).length=28:=by decide
shrincs_block bIdx   :=symRun {} (seg  0 10) (pcAt  0) 10
shrincs_block bNonce :=symRun {} (seg 10  6) (pcAt 10)  6
shrincs_block bCall1 :=symRun {} (seg 16  5) (pcAt 16)  5
shrincs_block bCall2 :=symRun {} (seg 21  6) (pcAt 21)  6
shrincs_block bExit  :=symRun {} (seg 27  1) (pcAt 27)  1
shrincs_block bHlpLp :=symRun {} (hlpPathLoop.take 12) 0x1a18#64 12
shrincs_block bHlpRt :=symRun {} (hlpPathLoop.drop 12) 0x1a48#64  1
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
private theorem runIdx {im : Image} (hc : CodeAt im 0x1c20 (Signer.batchInstalled fOpenCode))
    {s : MachineState} {gd : PairedVerify.Item} (hpc : s.pc=0x1c20#64) (hdig : Mid.DigMem s gd) :
    ∃ t,Steps im s 10 10 t /\ t.pc=pcAt 10 /\ t.getReg .x18=w (eighthIdx gd) /\
      ∀ a,t.getMem a=s.getMem a:=by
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
  refine ⟨_,st,rfl,?_,fun _ => rfl⟩
  change (((1#64 <<< ((s.getMem 0x1118#64).toNat % 64))+s.getMem 0x1110#64) <<< 3) +
      (s.getMem 0x1400#64 >>> 1)=w (eighthIdx gd)
  rw [hown,hu,hlf]
  have hmod : (w gd.pos.uLog).toNat % 64=(w gd.pos.uLog).toNat :=
    Nat.mod_eq_of_lt (by rw [bv_ofNat_toNat_of_lt (by omega)];omega)
  rw [hmod,hpow,hsum,hsh3,hshr1,bv_ofNat_add]
  rfl
private theorem runNonce {im : Image} (hc : CodeAt im 0x1c20 (Signer.batchInstalled fOpenCode))
    {s : MachineState} {j n : Nat} (hpc : s.pc=pcAt 10) (hj : j < 1024)
    (h18 : s.getReg .x18=w j)
    (hnc : s.getMem (0x60000#64+w (32*j+24))=w n) :
    ∃ t,Steps im s 6 6 t /\ t.pc=pcAt 16 /\
      t.getReg .x18=w j /\ t.getReg .x21=0x2000#64 /\
      MemEqOutside [(0x1a40,0x1a48)] s t /\ NonceAt t 4 n:=by
  have sub:=CodeAt.sub hc 10 6 (by rw [fOpenCode_len];decide)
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
    change (if a=0x1a40#64 then s.getMem (s.getReg .x18 <<< 5+0x60018#64) else s.getMem a) = _
    rw [haddr,hnc]
  refine ⟨_,st,rfl,h18,rfl,?_,?_⟩
  · intro a ha
    have ha':=ha _ List.mem_cons_self
    rw [hmem a,if_neg (fun e => by rw [e] at ha';simp at ha')]
  · unfold NonceAt ADDR_SMALL_DIGS
    change (bNonce.res.toState s).getMem 0x1a40#64=w n
    rw [hmem,if_pos rfl]
private theorem runCall1 {im : Image} (hc : CodeAt im 0x1c20 (Signer.batchInstalled fOpenCode))
    {s : MachineState} {j : Nat} (hpc : s.pc=pcAt 16) (hj : j < 1024)
    (h18 : s.getReg .x18=w j) (h21 : s.getReg .x21=0x2000#64) :
    ∃ t,Steps im s 5 5 t /\ t.pc=0x1a18#64 /\
      t.getReg .x6=0xffffffffffffffe0#64 /\ t.getReg .x7=w (j / 8) /\
      t.getReg .x9=0x70000#64 /\ t.getReg .x18=w j /\
      t.getReg .x19=0x2060#64 /\ t.getReg .x21=pcAt 21 /\
      ∀ a,t.getMem a=s.getMem a:=by
  have sub:=CodeAt.sub hc 16 5 (by rw [fOpenCode_len];decide)
  have st:=symRun_sound bCall1 sub s hpc trivial
  refine ⟨_,st,rfl,rfl,?_,rfl,h18,?_,rfl,fun _ => rfl⟩
  · simp only [Result.toState_getReg,bCall1.res,RegFile.get,E.eval,BinOp.eval,h18]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega),show 3 % 64=3 from rfl,
      Nat.shiftRight_eq_div_pow,bv_ofNat_toNat_of_lt (by omega)]
  · simp only [Result.toState_getReg,bCall1.res,RegFile.get,E.eval,BinOp.eval,h21]; decide
private theorem runCall2 {im : Image} (hc : CodeAt im 0x1c20 (Signer.batchInstalled fOpenCode))
    {s : MachineState} {j : Nat} (hpc : s.pc=pcAt 21) (h18 : s.getReg .x18=w j) :
    ∃ t,Steps im s 6 6 t /\ t.pc=0x1a18#64 /\
      t.getReg .x6=32#64 /\ t.getReg .x7=1#64 /\
      t.getReg .x9=0x60000#64 /\ t.getReg .x18=w j /\
      t.getReg .x19=0x30a0#64 /\ t.getReg .x21=pcAt 27 /\
      ∀ a,t.getMem a=s.getMem a:=by
  have sub:=CodeAt.sub hc 21 6 (by rw [fOpenCode_len];decide)
  have st:=symRun_sound bCall2 sub s hpc trivial
  exact ⟨_,st,rfl,rfl,rfl,rfl,h18,rfl,rfl,fun _ => rfl⟩
private theorem runHlpStep {im : Image} (hloop : CodeAt im 0x1a18 hlpPathLoop)
    {s : MachineState} {base dst stop i : Nat} {stride : Word} {nd : Node}
    (hbase : base = 0x60000 \/ base = 0x70000)
    (hi : i < 1024) (hstop : stop < 1024)
    (hdst8 : dst % 8 = 0) (hdstHi : dst + 32 ≤ MEMORY_BYTES)
    (hpc : s.pc=0x1a18#64) (h6 : s.getReg .x6=stride) (h7 : s.getReg .x7=w stop)
    (h9 : s.getReg .x9=w base) (h18 : s.getReg .x18=w i) (h19 : s.getReg .x19=w dst)
    (hnd : NodeAt s (w (base+32*(i ^^^ 1))) nd) :
    ∃ t,Steps im s 12 12 t /\
      t.pc=(if i / 2 = stop then 0x1a48#64 else 0x1a18#64) /\
      t.getReg .x6=stride /\ t.getReg .x7=w stop /\ t.getReg .x9=w base /\
      t.getReg .x18=w (i / 2) /\ t.getReg .x19=w dst + stride /\
      t.getReg .x21=s.getReg .x21 /\
      MemEqOutside [(dst,dst+32)] s t /\ NodeAt t (w dst) nd:=by
  have sub : CodeAt im 0x1a18 (hlpPathLoop.take 12) := by simpa using CodeAt.sub hloop 0 12 (by decide)
  obtain ⟨hsh,hsr,hxb⟩ := idx_arith i hi
  have hsrc : w base + ((w i ^^^ 1#64) <<< 5) = w (base + 32 * (i ^^^ 1)) := by
    rw [hsh, bv_ofNat_add]
  have hok : bHlpLp.res.obligs s := by
    simp only [Result.obligs,bHlpLp.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      h9,h18,h19,show (5#64 : Word).toNat % 64=5 from rfl,hsrc,BitVec.add_zero]
    rw [show (8#64 : Word)=w 8 from rfl,show (16#64 : Word)=w 16 from rfl,
      bv_ofNat_add,bv_ofNat_add,bv_ofNat_add,bv_ofNat_add]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> refine valid8 ?_ ?_ <;> (try unfold MEMORY_BYTES at *) <;> omega
  have st := symRun_sound bHlpLp sub s hpc hok
  set t := bHlpLp.res.toState s
  have hmem : ∀ b, t.getMem b =
      if b = w dst + 16#64 then w (nodeHiBit nd)
      else if b = w dst + 8#64 then nodeLo1 nd
      else if b = w dst then nodeLo0 nd else s.getMem b := fun b => by
    simp only [t,Result.toState_getMem,bHlpLp.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h9,h18,h19,show (5#64 : Word).toNat % 64=5 from rfl,hsrc,BitVec.add_zero]
    rw [hnd.1,hnd.2.1,hnd.2.2]
  obtain ⟨m0,m1,m2,hfr⟩ := sto3 (by unfold MEMORY_BYTES at hdstHi; omega) hmem
  have hpc' : t.pc = if i / 2 = stop then 0x1a48#64 else 0x1a18#64 := by
    have heq : (w (i / 2) = w stop) ↔ (i / 2 = stop) := by
      constructor
      · intro h; have := congrArg BitVec.toNat h
        rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
      · intro h; rw [h]
    simp only [t,Result.toState_pc,bHlpLp.res,E.eval,BinOp.eval,CmpOp.eval,
      h7,h18,show (1#64 : Word).toNat % 64=1 from rfl,hsr,bne_iff_ne,ne_eq,heq]
    by_cases h : i / 2 = stop <;> simp [h]
  refine ⟨t,st,hpc',h6,h7,h9,?_,?_,rfl,hfr,⟨m0,m1,m2⟩⟩
  · simp only [t,Result.toState_getReg,bHlpLp.res,RegFile.get,E.eval,BinOp.eval,
      h18,show (1#64 : Word).toNat % 64=1 from rfl,hsr]
  · simp only [t,Result.toState_getReg,bHlpLp.res,RegFile.get,E.eval,BinOp.eval,h19,h6]
private theorem runHlpRet {im : Image} (hloop : CodeAt im 0x1a18 hlpPathLoop)
    {s : MachineState} {retPC : Word} (hpc : s.pc=0x1a48#64)
    (h21 : s.getReg .x21=retPC) (hret : retPC &&& ~~~1#64 = retPC) :
    ∃ t,Steps im s 1 1 t /\ t.pc=retPC /\
      t.getReg .x18=s.getReg .x18 /\ ∀ a,t.getMem a=s.getMem a:=by
  have sub : CodeAt im 0x1a48 (hlpPathLoop.drop 12) := by simpa [hlpPathLoop] using CodeAt.sub hloop 12 1 (by decide)
  have st := symRun_sound bHlpRt sub s hpc trivial
  refine ⟨_,st,?_,rfl,fun _ => rfl⟩
  simp only [Result.toState_pc,bHlpRt.res,E.eval,BinOp.eval,h21]
  change retPC &&& ~~~1#64 = retPC; exact hret
private theorem runMid3 {im : Image} (hloop : CodeAt im 0x1a18 hlpPathLoop)
    {s : MachineState} {j : Nat} {e0 e1 e2 : Node}
    (hj : j < 1024) (hjge : 8 ≤ j) (hpc : s.pc=0x1a18#64)
    (h6 : s.getReg .x6=0xffffffffffffffe0#64) (h7 : s.getReg .x7=w (j / 8))
    (h9 : s.getReg .x9=0x70000#64) (h18 : s.getReg .x18=w j)
    (h19 : s.getReg .x19=0x2060#64) (h21 : s.getReg .x21=pcAt 21)
    (hm0 : NodeAt s (w (0x70000+32*(j ^^^ 1))) e0)
    (hm1 : NodeAt s (w (0x70000+32*(j / 2 ^^^ 1))) e1)
    (hm2 : NodeAt s (w (0x70000+32*(j / 4 ^^^ 1))) e2) :
    ∃ t,Steps im s 37 37 t /\ t.pc=pcAt 21 /\ t.getReg .x18=w (j / 8) /\
      MemEqOutside [(slotA 1,slotA 4)] s t /\
      NodeAt t (w (slotA 3)) e0 /\ NodeAt t (w (slotA 2)) e1 /\ NodeAt t (w (slotA 1)) e2:=by
  have b1 : (j / 2 ^^^ 1) < 1024 := (idx_arith (j / 2) (by omega)).2.2
  have b2 : (j / 4 ^^^ 1) < 1024 := (idx_arith (j / 4) (by omega)).2.2
  obtain ⟨u1,st1,p1,u1_6,u1_7,u1_9,u1_18,u1_19,u1_21,f1,n0_1⟩ :=
    runHlpStep hloop (base:=0x70000) (dst:=0x2060) (stop:=j / 8) (Or.inr rfl) hj (by omega)
      (by decide) (by unfold MEMORY_BYTES; decide) hpc h6 h7 h9 h18 h19 hm0
  rw [if_neg (by omega)] at p1
  have u1_19' : u1.getReg .x19 = w 0x2040 := u1_19.trans (by decide)
  have hm1_1 : NodeAt u1 (w (0x70000+32*(j / 2 ^^^ 1))) e1 :=
    FtsSignP.node_frame f1 (by omega) (by simp; omega) hm1
  have hm2_1 : NodeAt u1 (w (0x70000+32*(j / 4 ^^^ 1))) e2 :=
    FtsSignP.node_frame f1 (by omega) (by simp; omega) hm2
  obtain ⟨u2,st2,p2,u2_6,u2_7,u2_9,u2_18,u2_19,u2_21,f2,n1_2⟩ :=
    runHlpStep hloop (base:=0x70000) (dst:=0x2040) (stop:=j / 8) (Or.inr rfl) (by omega) (by omega)
      (by decide) (by unfold MEMORY_BYTES; decide) p1 u1_6 u1_7 u1_9 u1_18 u1_19' hm1_1
  rw [show j / 2 / 2 = j / 4 by omega, if_neg (by omega)] at p2
  rw [show j / 2 / 2 = j / 4 by omega] at u2_18
  have u2_19' : u2.getReg .x19 = w 0x2020 := u2_19.trans (by decide)
  have hm2_2 : NodeAt u2 (w (0x70000+32*(j / 4 ^^^ 1))) e2 :=
    FtsSignP.node_frame f2 (by omega) (by simp; omega) hm2_1
  obtain ⟨u3,st3,p3,_,_,_,u3_18,_,u3_21,f3,n2_3⟩ :=
    runHlpStep hloop (base:=0x70000) (dst:=0x2020) (stop:=j / 8) (Or.inr rfl) (by omega) (by omega)
      (by decide) (by unfold MEMORY_BYTES; decide) p2 u2_6 u2_7 u2_9 u2_18 u2_19' hm2_2
  rw [show j / 4 / 2 = j / 8 by omega, if_pos rfl] at p3
  rw [show j / 4 / 2 = j / 8 by omega] at u3_18
  obtain ⟨t,st4,pt,t18,mt⟩ := runHlpRet hloop p3 (u3_21.trans (u2_21.trans (u1_21.trans h21))) (by decide)
  have hfr : MemEqOutside [(slotA 1, slotA 4)] s t := fun a ha => by
    have ha' := ha _ List.mem_cons_self; unfold slotA at ha'
    rw [mt, f3 a (by simp; omega), f2 a (by simp; omega), f1 a (by simp; omega)]
  refine ⟨t, Steps.of_eq (((st1.trans st2).trans st3).trans st4) (by decide) (by decide),
    pt, t18.trans u3_18, hfr, ?_, ?_, ?_⟩
  · exact nodeAt_same mt (FtsSignP.node_frame f3 (by unfold slotA; decide) (by simp [slotA])
      (FtsSignP.node_frame f2 (by unfold slotA; decide) (by simp [slotA]) n0_1))
  · exact nodeAt_same mt (FtsSignP.node_frame f3 (by unfold slotA; decide) (by simp [slotA]) n1_2)
  · exact nodeAt_same mt n2_3
private theorem runPathLoop {im : Image} (hloop : CodeAt im 0x1a18 hlpPathLoop)
    {j u : Nat} (hj : j / 2 ^ u = 1) (hu : u ≤ 6) (P : Nat → Node) :
    ∀ m k (s : MachineState), k + m + 1 = u →
      s.pc=0x1a18#64 → s.getReg .x6=32#64 → s.getReg .x7=1#64 → s.getReg .x9=0x60000#64 →
      s.getReg .x18=w (j / 2 ^ k) → s.getReg .x19=w (mnodeA k) → s.getReg .x21=pcAt 27 →
      (∀ d, k ≤ d → d < u → NodeAt s (0x60000#64 + w (32 * (j / 2 ^ d ^^^ 1))) (P d)) →
      ∃ t, Steps im s (12 * (m + 1) + 1) (12 * (m + 1) + 1) t /\ t.pc=pcAt 27 /\
        MemEqOutside [(mnodeA k, mnodeA u)] s t /\
        (∀ d, k ≤ d → d < u → NodeAt t (w (mnodeA d)) (P d)) := by
  have hj2 : j < 128 := by
    have h := Nat.lt_mul_div_succ j (Nat.two_pow_pos u)
    rw [hj] at h
    have := Nat.pow_le_pow_right (n:=2) (by decide) hu; omega
  have hlt : ∀ k, j / 2 ^ k < 128 := fun k => (Nat.div_le_self _ _).trans_lt hj2
  have hdiv : ∀ k, j / 2 ^ k / 2 = j / 2 ^ (k + 1) := fun k => by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  intro m
  induction m with
  | zero =>
    intro k s hk hpc h6 h7 h9 h18 h19 h21 hnd
    have hnd0 : NodeAt s (w (0x60000 + 32 * (j / 2 ^ k ^^^ 1))) (P k) := by
      change NodeAt s (BitVec.ofNat 64 (0x60000 + 32 * (j / 2 ^ k ^^^ 1))) (P k)
      rw [← bv_ofNat_add 0x60000]; exact hnd k le_rfl (by omega)
    obtain ⟨u1,st1,p1,_,_,_,_,_,u1_21,f1,n1⟩ :=
      runHlpStep hloop (base:=0x60000) (dst:=mnodeA k) (stop:=1) (Or.inl rfl)
        (by have := hlt k; omega) (by decide) (by unfold mnodeA; omega)
        (by unfold mnodeA MEMORY_BYTES; omega) hpc h6 h7 h9 h18 h19 hnd0
    obtain rfl : u = k + 1 := by omega
    rw [hdiv, hj, if_pos rfl] at p1
    obtain ⟨t,st2,pt,_,mt⟩ := runHlpRet hloop p1 (u1_21.trans h21) (by decide)
    refine ⟨t, Steps.of_eq (st1.trans st2) (by omega) (by omega), pt,
      fun a ha => (mt a).trans (f1 a (by intro r hr; rw [List.mem_singleton.1 hr]; have := ha _ List.mem_cons_self; unfold mnodeA at *; omega)),
      fun d hd1 hd2 => ?_⟩
    obtain rfl : d = k := by omega
    exact nodeAt_same mt n1
  | succ m ih =>
    intro k s hk hpc h6 h7 h9 h18 h19 h21 hnd
    have hnd0 : NodeAt s (w (0x60000 + 32 * (j / 2 ^ k ^^^ 1))) (P k) := by
      change NodeAt s (BitVec.ofNat 64 (0x60000 + 32 * (j / 2 ^ k ^^^ 1))) (P k)
      rw [← bv_ofNat_add 0x60000]; exact hnd k le_rfl (by omega)
    obtain ⟨u1,st1,p1,u1_6,u1_7,u1_9,u1_18,u1_19,u1_21,f1,n1⟩ :=
      runHlpStep hloop (base:=0x60000) (dst:=mnodeA k) (stop:=1) (Or.inl rfl)
        (by have := hlt k; omega) (by decide) (by unfold mnodeA; omega)
        (by unfold mnodeA MEMORY_BYTES; omega) hpc h6 h7 h9 h18 h19 hnd0
    have hne1 : j / 2 ^ (k + 1) ≠ 1 := by
      intro heq
      have hsub : 2 ^ u = 2 ^ (k + 1) * 2 ^ (u - (k + 1)) := by rw [← pow_add]; congr 1; omega
      have hge2 : 2 ≤ 2 ^ (u - (k + 1)) := Nat.le_self_pow (by omega) 2
      have := Nat.div_div_eq_div_mul j (2 ^ (k + 1)) (2 ^ (u - (k + 1)))
      rw [← hsub, hj, heq] at this; have : 1 / 2 ^ (u - (k + 1)) = 0 := Nat.div_eq_of_lt (by omega); omega
    rw [hdiv, if_neg hne1] at p1
    rw [hdiv] at u1_18
    have u1_19' : u1.getReg .x19 = w (mnodeA (k + 1)) := by
      rw [u1_19, show (32#64 : Word) = w 32 from rfl, bv_ofNat_add]; apply congrArg w; unfold mnodeA; omega
    have hnd1 : ∀ d, k + 1 ≤ d → d < u → NodeAt u1 (0x60000#64 + w (32 * (j / 2 ^ d ^^^ 1))) (P d) := fun d hd1 hd2 => by
      have hdlt : (j / 2 ^ d ^^^ 1) < 1024 := (idx_arith _ (by have := hlt d; omega)).2.2
      have h0 := hnd d (by omega) hd2
      change NodeAt u1 (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32 * (j / 2 ^ d ^^^ 1))) _
      rw [bv_ofNat_add] at h0 ⊢
      exact FtsSignP.node_frame f1 (by omega) (by simp [mnodeA]; omega) h0
    obtain ⟨t,st2,pt,f2,ht⟩ := ih (k + 1) u1 (by omega) p1 u1_6 u1_7 u1_9 u1_18 u1_19' (u1_21.trans h21) hnd1
    refine ⟨t, Steps.of_eq (st1.trans st2) (by omega) (by omega), pt, ?_, ?_⟩
    · intro a ha; have ha' := ha _ List.mem_cons_self
      rw [f2 a (by simp [mnodeA] at ha' ⊢; omega), f1 a (by simp [mnodeA] at ha' ⊢; omega)]
    · intro d hd1 hd2
      by_cases hdk : d = k
      · subst hdk; exact FtsSignP.node_frame f2 (by unfold mnodeA; omega) (by simp [mnodeA]; omega) n1
      · exact ht d (by omega) hd2
private theorem runExit {im : Image} (hc : CodeAt im 0x1c20 (Signer.batchInstalled fOpenCode))
    {s : MachineState} (hpc : s.pc=pcAt 27) :
    ∃ t,Steps im s 1 1 t /\ t.pc=0x30dc#64 /\ ∀ a,t.getMem a=s.getMem a:=
  ⟨_,symRun_sound bExit (CodeAt.sub hc 27 1 (by decide)) s hpc trivial,rfl,fun _ => rfl⟩
end RvsFOpenP
theorem fOpen_run {im : Image} (hc : CodeAt im 0x1c20 (Signer.batchInstalled fOpenCode))
    (hloop : CodeAt im 0x1a18 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop) : FOpenSpec im:=by
  intro s gd q g es hpc hdig hpair hguard hedges
  set j:=RvsFOpenP.eighthIdx gd
  set f:=openFts (PairedVerify.old gd) q g es
  have huMem:=FtsSignP.uLog_mem gd.pos
  have huB : 4 ≤ gd.pos.uLog /\ gd.pos.uLog ≤ 6:=by rcases huMem with h | h | h <;> omega
  obtain ⟨_,hj,hjdiv,_,_⟩:=RvsFOpenP.eighth_bounds gd
  have hj8 : j / 8 / 2 ^ gd.pos.uLog=1:=by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← show (2 : Nat) ^ 3=8 from rfl,← pow_add]
    exact hjdiv
  have hjge : 8 ≤ j := by
    have hpow : 16 ≤ 2 ^ gd.pos.uLog := by rcases huMem with h | h | h <;> rw [h] <;> decide
    have hle := Nat.div_mul_le_self (j / 8) (2 ^ gd.pos.uLog)
    rw [hj8, Nat.one_mul] at hle; omega
  obtain ⟨hnc,hm2,hm1,hm0,hpaths⟩:=RvsFOpenP.opens_pair gd hpair g es
  obtain ⟨s1,st1,pc1,r18,mem1⟩:=RvsFOpenP.runIdx hc hpc hdig
  have hnc1 : s1.getMem (0x60000#64+w (32*j+24))=w f.nonce := (mem1 _).trans hnc
  obtain ⟨s2,st2,pc2,s2_18,s2_21,f2,nc2⟩ := RvsFOpenP.runNonce hc pc1 hj r18 hnc1
  obtain ⟨s2b,st2b,pc2b,s2b_6,s2b_7,s2b_9,s2b_18,s2b_19,s2b_21,mem2b⟩ :=
    RvsFOpenP.runCall1 hc pc2 hj s2_18 s2_21
  have b0:=(RvsFOpenP.idx_arith j hj).2.2
  have b1:=(RvsFOpenP.idx_arith (j / 2) (by omega)).2.2
  have b2:=(RvsFOpenP.idx_arith (j / 4) (by omega)).2.2
  have liftMid : ∀ {idx : Nat} {nd : Node},idx < 1024 ->
      NodeAt s (w (0x70000+32*idx)) nd -> NodeAt s2b (w (0x70000+32*idx)) nd :=
    fun hidx h => RvsFOpenP.nodeAt_same mem2b (FtsSignP.node_frame f2 (by omega) (by simp;omega) (RvsFOpenP.nodeAt_same mem1 h))
  obtain ⟨s3,st3,pc3,s3_18,f3,e0_3,e1_3,e2_3⟩ :=
    RvsFOpenP.runMid3 hloop hj hjge pc2b s2b_6 s2b_7 s2b_9 s2b_18 s2b_19 s2b_21
      (liftMid b0 hm0) (liftMid b1 hm1) (liftMid b2 hm2)
  obtain ⟨s4,st4,pc4,s4_6,s4_7,s4_9,s4_18,s4_19,s4_21,mem4⟩ :=
    RvsFOpenP.runCall2 hc pc3 s3_18
  have hpaths4 : ∀ d, 0 ≤ d → d < gd.pos.uLog →
      NodeAt s4 (0x60000#64+w (32*(j / 8 / 2 ^ d ^^^ 1))) (f.path.getD d 0):=fun d _ hd => by
    have hklt : j / 8 / 2 ^ d ^^^ 1 < 1024 :=
      (RvsFOpenP.idx_arith _ (by have:=Nat.div_le_self (j / 8) (2 ^ d);omega)).2.2
    have h0 : NodeAt s (BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*(j / 8 / 2 ^ d ^^^ 1)))
        (f.path.getD d 0):=hpaths d hd
    change NodeAt s4 (BitVec.ofNat 64 0x60000+BitVec.ofNat 64 (32*(j / 8 / 2 ^ d ^^^ 1))) _
    rw [bv_ofNat_add] at h0 ⊢
    exact RvsFOpenP.nodeAt_same mem4
      (FtsSignP.node_frame f3 (by omega) (by simp [slotA];omega)
        (RvsFOpenP.nodeAt_same mem2b
          (FtsSignP.node_frame f2 (by omega) (by simp;omega) (RvsFOpenP.nodeAt_same mem1 h0))))
  obtain ⟨m,hm⟩ : ∃ m,m+1=gd.pos.uLog:=⟨gd.pos.uLog - 1,by omega⟩
  obtain ⟨s5,st5,pc5,f5,hpath5⟩:=RvsFOpenP.runPathLoop hloop hj8 (by omega)
    (fun k => f.path.getD k 0) m 0 s4 (by omega) pc4 s4_6 s4_7 s4_9
    (by rw [pow_zero,Nat.div_one];exact s4_18) s4_19 s4_21 hpaths4
  rw [hm] at st5
  obtain ⟨t,st6,pct,mem6⟩:=RvsFOpenP.runExit hc pc5
  have hsteps : Steps im s (66+12*gd.pos.uLog) (66+12*gd.pos.uLog) t:=by
    have h:=(((((st1.trans st2).trans st2b).trans st3).trans st4).trans st5).trans st6
    simpa only [show 10+6+5+37+6+(12*gd.pos.uLog+1)+1=66+12*gd.pos.uLog by omega] using h
  have hframe : MemEqOutside fWrites s t:=by
    intro a ha
    have ha':=ha
    simp only [fWrites,List.forall_mem_cons] at ha'
    rw [mem6,f5 a (by simp [mnodeA] at ha' ⊢;omega),mem4,
      f3 a (by simp [slotA] at ha' ⊢;omega),mem2b,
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
        · exact liftSlot (by decide) e2_3
        · exact liftSlot (by decide) e1_3
        · exact liftSlot (by decide) e0_3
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
            ((FtsSignP.getMem_frame (n:=0x1a40) f3 (by decide) (by simp [slotA])).trans
              ((mem2b _).trans nc2))))
  exact ⟨t,66+12*gd.pos.uLog,66+12*gd.pos.uLog,by omega,by omega,
    hsteps,pct,hframe,hfts⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
