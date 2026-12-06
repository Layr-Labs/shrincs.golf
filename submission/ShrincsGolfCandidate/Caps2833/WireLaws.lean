import ShrincsGolfCandidate.Caps2833.WireBounds

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

attribute [local irreducible] pack digit

theorem plane_block (r : Bool) (m : Material) (g : Nat) (hg : g<4) :
    plane r m (5+g) = block m g := by interval_cases g <;> rfl

theorem high_fields {r : Bool} {m : Material} (h : Valid r m) (p : Nat → Nat)
    (hp : ∀ i<10, p i=plane r m i) (i : Nat) (hi' : i<173) :
    getHigh r p i = hi m i := by
  by_cases a : i<144
  · have g : i/36<4 := by omega
    have j : i%36<36 := Nat.mod_lt _ (by decide)
    have b : ∀ k<36, hi m (36*(i/36)+k)<radix := fun k hk=>hi_bound h _ (by omega)
    simp only [getHigh,if_pos a,hp _ (by omega : 5+i/36<10),plane_block _ _ _ g,block,
      digit_pack _ _ b j]
    congr 1; omega
  · have t : i-144<29 := by omega
    simp only [getHigh,if_neg a,hp 9 (by decide)]
    change digit (tailRad r) (pack (tailRad r) (tailValue r m) 38) (i-144) = _
    rw [digit_pack _ _ (tail_bound h) (by omega),tailValue, if_pos t]
    congr 1; omega

theorem modpack_get (a : Nat→Nat) {n i b : Nat} (hb : 0<b) (hi' : i<n) :
    digit (fun _=>b) (pack (fun _=>b) (fun j=>a j%b) n) i = a i%b :=
  digit_pack _ _ (fun _ _=>Nat.mod_lt _ hb) hi'

theorem extract_pair (v b : Nat) :
    v%b + b*((v/b)%2+2*(v/(2*b))) = v := by
  rw [Nat.mul_comm 2 b,← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]

theorem salt_fields {r : Bool} {m : Material} (h : Valid r m) (p : Nat → Nat)
    (hp : ∀ i<10, p i=plane r m i) : readSalt p=m.salt := by
  have hh := high_fields h p hp 0 (by decide)
  change digit (fun _=>radix) (p 5) 0 = m.salt/(2*nodeBase) at hh
  unfold readSalt
  rw [hh,hp 2 (by decide),hp 4 (by decide)]
  exact extract_pair _ _

theorem four_coarse (r : Bool) (m : Material) (i : Fin 4) :
    four (coarse r m) i.val = m.counters i / bucket r i.val := by fin_cases i <;> rfl

theorem assemble_fields {r : Bool} {m : Material} (h : Valid r m) (p : Nat → Nat)
    (hp : ∀ i<10, p i=plane r m i) : assemble r p = m := by
  have tail (j : Nat) (hj : j<38) : digit (tailRad r) (p 9) j = tailValue r m j := by
    rw [hp 9 (by decide)]
    exact digit_pack _ _ (tail_bound h) hj
  apply Material.ext
  · funext i
    have hi' := i.isLt
    change digit (fun _=>nodeBase) (p 0) i.val +
      nodeBase*(if i.val<136 then digit (fun _=>2) (p 3) i.val + 2*getHigh r p (i.val+1)
      else getHigh r p (i.val+1)) = m.nodes i
    rw [hp 0 (by decide),high_fields h p hp _ (by omega)]
    have low : digit (fun _=>nodeBase) (plane r m 0) i.val = m.nodes i % nodeBase := by
      exact modpack_get (atN m.nodes) (by decide) hi' |>.trans (by rw [atN_fin])
    rw [low]
    simp only [hi,atN_fin]
    by_cases small : i.val<136
    · have extra : digit (fun _=>2) (plane r m 3) i.val = (m.nodes i/nodeBase)%2 := by
        exact (modpack_get (fun j=>atN m.nodes j/nodeBase) (by decide) small).trans (by rw [atN_fin])
      rw [if_pos small,hp 3 (by decide),extra,nodeFactor,if_pos small]
      exact extract_pair _ _
    · rw [if_neg small,nodeFactor,if_neg small,Nat.one_mul,Nat.mod_add_div]
  · funext i
    have hi' := i.isLt
    change digit (fun _=>quotientBase) (p 1) i.val + quotientBase*digit (tailRad r) (p 9) (29+i.val) = _
    rw [hp 1 (by decide),tail _ (by omega)]
    have low : digit (fun _=>quotientBase) (plane r m 1) i.val = m.quotients i % quotientBase := by
      exact (modpack_get (atN m.quotients) (by decide) hi').trans (by rw [atN_fin])
    rw [low]
    simp only [tailValue, if_neg (by omega : ¬29+i.val<29), if_pos (by omega : 29+i.val<33),
      Nat.add_sub_cancel_left,atN_fin, Nat.mod_add_div]
  · exact salt_fields h p hp
  · funext i
    have hi' := i.isLt
    change digit (tailRad r) (p 9) (33+i.val) +
      bucket r i.val * four (Simplex.decode4 (digit (tailRad r) (p 9) 37)) i.val = m.counters i
    rw [tail _ (by omega),tail 37 (by decide)]
    have rank : tailValue r m 37 = Simplex.encode4 (coarse r m) := rfl
    rw [rank, Simplex.decode4_encode _ h.2.2.2, four_coarse]
    simp only [tailValue,if_neg (by omega : ¬33+i.val<29),if_neg (by omega : ¬33+i.val<33),
      if_pos (by omega : 33+i.val<37),Nat.add_sub_cancel_left,atN_fin,Nat.mod_add_div]

theorem assemble_encode {r : Bool} {m : Material} (h : Valid r m) :
    assemble r (readPlane (encode r m)) = m := assemble_fields h _ (readPlane_encode h)

theorem decode_encode {r : Bool} {m : Material} (h : Valid r m) :
    decode r (encode r m) = some m := by simp [decode, assemble_encode h,h]

theorem saltOf_encode {r : Bool} {m : Material} (h : Valid r m) :
    saltOf (encode r m) = some m.salt := saltOf_decode (decode_encode h)
end F5Caps2833.Wire
