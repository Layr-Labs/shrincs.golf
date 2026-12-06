import ShrincsGolfCandidate.Caps2833.Security.ForestSpatialTree
import ShrincsGolfCandidate.Caps2833.Forest.PublicGuardArg

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy Disclosure
open F5Caps2833.Address (flat flat_bound)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
noncomputable section

private abbrev indexOf (r : Fin 12) (o i : Nat) := o * 2 ^ rowDepth r + i

private theorem group_range {p : Site} {r : Fin 12} {o i : Nat} (h : LegalGuard p r o i) :
    indexOf r o i / 512 < (if r.val = 5 then 8 else 4) := by
  obtain ⟨on,ho,hi⟩ := h
  have rows : r.val = 5 ∨ r.val = 11 := by simpa only [guarded,decide_eq_true_eq] using on
  rcases rows with e | e <;> simp [indexOf,e,nOwners,rowDepth] at ho hi ⊢ <;> omega

open private chunks chunks_get guard_reaches from ShrincsGolfCandidate.Caps2833.Forest.PublicGuardArg in
private theorem seed_coord {p : Site} {r : Fin 12} {o i : Nat} (live : LegalGuard p r o i) :
    let x := indexOf r o i
    let qs := guardQ (Forest.canonical p) r (x/512)
    ∃ hp : ∃ t,Reaches t ⟨0,512,x%512⟩ qs,
      guardArg p r o i = .seed (coordinate ⟨0,512,x%512⟩ qs hp) := by
  let x := indexOf r o i
  have hg := group_range live
  have hi : x % 512 < 512 := Nat.mod_lt _ (by decide)
  have reached := guard_reaches (Forest.canonical p) r live.1 (x/512) (x%512) hg hi
  have get := chunks_get (guardWord (Forest.canonical p) r) (if r.val=5 then 8 else 4) 512 (x/512) (x%512) hg hi
  rw [show x/512*512+x%512=x by omega] at get
  have args : guardArgs (Forest.canonical p) r=chunks (guardWord (Forest.canonical p) r) (if r.val=5 then 8 else 4) 512 := by
    simp only [guardArgs,live.1,Bool.not_true,Bool.false_eq_true,if_false];rfl
  refine ⟨reached,?_⟩
  change ((guardArgs (Forest.canonical p) r)[x]?).getD .zero = _
  rw [args,get]
  exact dif_pos reached

private def header (q : Query) := (address q).1.toNat
private def treeField (q : Query) := (address q).2.toNat

open private frame_address from ShrincsGolfCandidate.Caps2833.Security.PublicAddress in
private theorem guard_frame (p : Site) (r : Fin 12) (g : Nat) (hg : g < 8) :
    header (guardQ (Forest.canonical p) r g 0 0) = 46 + 256*r.val + 4096*(258*g) ∧
    treeField (guardQ (Forest.canonical p) r g 0 0) = flat p := by
  have rp := r.isLt
  have fp := flat_bound p
  have addr : address (guardQ (Forest.canonical p) r g 0 0) = PublicPlant.site (46+256*r.val+4096*(258*g)) (flat p) := by
    simp only [guardQ,Forest.canonical,Forest.privateQuery,Nat.add_zero,frame_address]
  simp only [header,treeField,addr,PublicPlant.site,BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

private def lowTag (q : Query) := q.2.toNat%256
private theorem first_guard (d : Decoded) (r : Fin 12) (g : Nat) : lowTag (guardQ d r g 0 0)=46 := by
  simp only [lowTag,guardQ,Forest.privateQuery,Forest.frame,BitVec.toNat_ofNat]
  omega
private theorem first_start (l tree idx : Nat) : lowTag (Logical.privateQuery 0 45 l tree idx)=45 := by
  simp only [lowTag,Logical.privateQuery,BitVec.toNat_ofNat]
  omega

private theorem coordinate_injective {p q : Site} {r s : Fin 12} {o i h j : Nat} {k : SeedCoord}
    (a : LegalGuard p r o i) (b : LegalGuard q s h j)
    (e : guardArg p r o i = .seed k) (f : guardArg q s h j = .seed k) :
    p=q ∧ r=s ∧ o=h ∧ i=j := by
  obtain ⟨first,fstSeed⟩:=seed_coord a
  obtain ⟨second,sndSeed⟩:=seed_coord b
  have eq := Arg.seed.inj ((fstSeed.symm.trans e).trans (f.symm.trans sndSeed))
  obtain ⟨_,slot,frameEq⟩ := coordinate_same first second eq
  have hp := group_range a
  have hq := group_range b
  have G := guard_frame p r (indexOf r o i/512) (by split at hp <;> omega)
  have H := guard_frame q s (indexOf s h j/512) (by split at hq <;> omega)
  have msg := frameEq (0 : SecretKey)
  have samePos := G.2.symm.trans ((congrArg treeField msg).trans H.2)
  have pos : p=q:=F5Caps2833.Address.flat_injective samePos
  have word := G.1.symm.trans ((congrArg header msg).trans H.1)
  have rlim := r.isLt
  have slim := s.isLt
  have roweq : r=s := Fin.ext (by omega)
  subst s
  change indexOf r o i%512=indexOf r h j%512 at slot
  have x : indexOf r o i=indexOf r h j := by omega
  obtain ⟨_,_,ii⟩:=a
  obtain ⟨_,_,jj⟩:=b
  have oi : o=h := by
    have divEq:=congrArg (fun t:Nat=>t/(2^rowDepth r)) x
    change (o * 2^rowDepth r+i) / 2^rowDepth r = (h * 2^rowDepth r+j) / 2^rowDepth r at divEq
    rw [Nat.mul_comm o, Nat.mul_comm h, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt ii,Nat.div_eq_of_lt jj,Nat.add_zero,Nat.add_zero] at divEq
    exact divEq
  subst h
  exact ⟨pos,rfl,rfl,Nat.add_left_cancel x⟩

private theorem outside_disjoint {p : Site} {r : Fin 12} {o i : Nat} {k : SeedCoord}
    (live : LegalGuard p r o i) (e : guardArg p r o i = .seed k) : ¬Outside (.inl k) := by
  rintro ⟨l,tree,lf,c,start⟩
  obtain ⟨reach,seed⟩ := seed_coord live
  unfold startArg at start
  dsimp only at start
  split at start
  next hx =>
    have eq:= Arg.seed.inj (start.trans (e.symm.trans seed))
    obtain ⟨_,_,same⟩ := coordinate_same hx reach eq
    have equal := congrArg lowTag (same (0:SecretKey))
    rw [first_guard] at equal
    change lowTag (Logical.privateQuery 0 45 l tree _)=46 at equal
    rw [first_start] at equal
    contradiction
  next => contradiction

theorem private_code : PrivateCode := by
  refine ⟨?_,?_,?_⟩
  · intro p r o i h; exact ForestRecipe.guard_arg p r o i h.1 h.2.1 h.2.2
  · intro p r o i q s h j k a b e f; exact coordinate_injective a b e f
  · intro p r o i k h e; exact outside_disjoint h e
#print axioms private_code
end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
