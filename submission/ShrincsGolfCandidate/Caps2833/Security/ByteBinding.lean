import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.ByteBinding
open ShrincsGolf F5Caps2833 Logical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem atLayer (r : Bool) (m : Wire.Material) (l : Fin 4) :
    (htNodes r m).atLayer l.val=layerNodes r m l := by fin_cases l <;> rfl

private def located (r : Bool) (i : Fin 172) : Prop :=
  match locate r i.val with
  | .forest j=>j<52+r.toNat ∧ fi j=i.val
  | .chain l j=>l<4 ∧ j<(params r l).len ∧ ci r l j=i.val
  | .outer l j=>l<4 ∧ j<(params r l).height-1 ∧ mi r l j=i.val

private instance (r : Bool) (i : Fin 172) : Decidable (located r i) := by
  unfold located; split <;> infer_instance

private theorem all_slots (r : Bool) (i : Fin 172) : located r i := by
  have all : ∀u : Bool, ∀z : Fin 172, located u z := by decide +kernel
  exact all r i

/-- The signer serialization uses all 172 transmitted nodes and all eight
counter/quotient fields, even when the deeper route changes a segment length. -/
theorem material_all (r : Bool) (m : Wire.Material) :
    material r m.salt (forestNodes r m) (htNodes r m)=m := by
  apply Wire.Material.ext
  · funext i
    obtain check:=all_slots r i
    unfold located at check
    cases tag : locate r i.val with
    | forest j =>
      simp only [tag] at check
      simp [material,tag,Wire.atN,forestNodes,check.1,check.2,i.isLt]
    | chain l j =>
      simp only [tag] at check
      let z : Fin 4 := ⟨l,check.1⟩
      have slot := atLayer r m z
      change (htNodes r m).atLayer l = layerNodes r m z at slot
      simp [material,tag,slot,layerNodes,z,check.2.1,check.2.2,List.getElem?_ofFn,Wire.atN,i.isLt]
    | outer l j =>
      simp only [tag] at check
      let z : Fin 4 := ⟨l,check.1⟩
      have slot := atLayer r m z
      change (htNodes r m).atLayer l = layerNodes r m z at slot
      simp [material,tag,slot,layerNodes,z,check.2.1,check.2.2,List.getElem?_ofFn,Wire.atN,i.isLt]
  · funext i; simp [material,atLayer,layerNodes]
  · rfl
  · funext i; simp [material,atLayer,layerNodes]

/-- Recover exactly the originally accepted bytes from their verified openings
and salt, even for an arbitrary adversarial bit string. -/
theorem full_bytes {r : Bool} {a b : Bytes 2833} {ma mb : Wire.Material}
    (da : Wire.decode r a=some ma) (db : Wire.decode r b=some mb)
    (salt : ma.salt=mb.salt) (forest : forestNodes r ma=forestNodes r mb)
    (ht : htNodes r ma=htNodes r mb) : a=b := by
  have eq : ma=mb := by
    calc
      ma = _ := (material_all r ma).symm
      _ = material r mb.salt (forestNodes r mb) (htNodes r mb) := by rw [salt,forest,ht]
      _ = mb := material_all r mb
  exact (Wire.encode_decode da).symm.trans ((congrArg (Wire.encode r) eq).trans (Wire.encode_decode db))

theorem accepted {h : Hash} {pk : PublicKey} {m : Message} {s : Bytes 2833}
    (ok : Logical.verify h pk m s=true) :
    ∃ (d : Forest.Decoded) (mat : Wire.Material) (root : BitVec 256),
      Forest.decode (h (Forest.hmsgQuery mat.salt m))=some d ∧
      Wire.decode d.route s=some mat ∧
      htVerify h d.position (Forest.verify h d (forestNodes d.route mat)) (htNodes d.route mat)=some root ∧
      BitVec.ofNat 128 (Logical.project 112 root)=pk := by
  unfold Logical.verify Logical.check at ok
  cases hs : Wire.saltOf s with
  | none=>simp [hs] at ok
  | some salt=>
    cases hd : Forest.decode (h (Forest.hmsgQuery salt m)) with
    | none=>simp [hs,hd] at ok
    | some d=>
      cases hm : Wire.decode d.route s with
      | none=>simp [hs,hd,hm] at ok
      | some material=>
        have he : salt=material.salt := Option.some.inj (hs.symm.trans (Wire.saltOf_decode hm))
        cases hh : htVerify h d.position (Forest.verify h d (forestNodes d.route material)) (htNodes d.route material) with
        | none=>simp [hs,hd,hm,hh] at ok
        | some root=>
          exact ⟨d,material,root,he ▸ hd,hm,hh,by simpa [hs,hd,hm,hh] using ok⟩

#print axioms full_bytes
#print axioms accepted
end ShrincsGolfCandidate.Caps2833.Security.ByteBinding
