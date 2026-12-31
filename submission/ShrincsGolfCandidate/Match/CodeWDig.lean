import ShrincsGolfCandidate.Match.CodeWBase
import ShrincsGolfCandidate.Match.CodeWPlain
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.DigestProof
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW.Dig
open ShrincsGolfCandidate.S2795 (FracCodec.encode_decode FracCodec.decode_encode FracCodec.encode_lt FracCodec.valid_cons)
open ShrincsGolfCandidate.S2795.FracCodec (decode encode valid)
open ShrincsGolfCandidate.S2795.DigestCode (decode_add_mul encode_decode_mod field_spec carry_parts forall_fin15)
structure Par where
  (R1 R2 R3 N1 D1 N3 D3 T1 O1 T3 O3 T : Nat)
namespace Par
variable (p : Par)
abbrev W1 : Nat := 64 - p.R1
abbrev W2 : Nat := 64 - p.R2
abbrev W3 : Nat := 64 - p.R3
def BASE : Nat := p.O1 * p.O3 * 255
def MID : Nat := 255 ^ 6
def Q1 : Nat := 2 ^ p.W1 / p.BASE
def Q2 : Nat := 2 ^ p.W2 / MID
def Q3 : Nat := 2 ^ p.W3 / MID
def K : Nat := p.Q1 * p.Q3 / p.T
abbrev MULT : Nat := p.Q2 * p.K
abbrev Z1 : Nat := 5 * p.D1 + 6 * (p.N1 - p.D1)
abbrev Z3 : Nat := 5 * p.D3 + 6 * (p.N3 - p.D3)
abbrev Z : Nat := 2 ^ 18 * p.Z1 * p.Z3
def OK : Prop := p.R1 ≤ 64 ∧ p.R2 ≤ 64 ∧ p.R3 ≤ 64 ∧ 64 + p.R1 + p.R2 + p.R3 = 18 + p.T1 + p.T3 + 70 ∧ p.Z1 = 2 ^ p.T1 * p.O1 ∧ p.Z3 = 2 ^ p.T3 * p.O3 ∧
  p.D1 < p.N1 ∧ p.D3 < p.N3 ∧ 0 < p.O1 ∧ 0 < p.O3 ∧ 0 < p.T ∧ 0 < p.Q3
instance : Decidable p.OK := by unfold OK; infer_instance
end Par
variable {p : Par}
def pick (D v : Nat) : Nat := if v < 5 * D then v / 5 else D + (v - 5 * D) / 6
def lw (D lf : Nat) : Nat := if D ≤ lf then 6 else 5
theorem pick_lt {D N v : Nat} (hv : v < 5 * D + 6 * (N - D)) (h : D < N) : pick D v < N := by unfold pick; split_ifs <;> omega
structure Pos (p : Par) where
  lf0 : Fin 512
  lf1 : Fin p.N1
  lf2 : Fin 512
  lf3 : Fin p.N3
  deriving DecidableEq
def posEquiv : Pos p ≃ Fin 512 × Fin p.N1 × Fin 512 × Fin p.N3 where
  toFun x := (x.lf0, x.lf1, x.lf2, x.lf3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (Pos p) := Fintype.ofEquiv _ posEquiv.symm
def Pos.slot (x : Pos p) : Nat := lw p.D1 x.lf1.val * lw p.D3 x.lf3.val
structure Good (p : Par) where
  pos : Pos p
  ch : Choice
  deriving DecidableEq
def raw (p : Par) (a : BitVec 256) : Nat :=
  (a.extractLsb' 0 64).toNat + 2 ^ 64 * ((a.extractLsb' 64 p.R1).toNat + 2 ^ p.R1 * ((a.extractLsb' 128 p.R2).toNat + 2 ^ p.R2 * (a.extractLsb' 192 p.R3).toNat))
def f1 (p : Par) (a : BitVec 256) : Nat := (a.extractLsb' (64 + p.R1) p.W1).toNat
def f2 (p : Par) (a : BitVec 256) : Nat := (a.extractLsb' (128 + p.R2) p.W2).toNat
def f3 (p : Par) (a : BitVec 256) : Nat := (a.extractLsb' (192 + p.R3) p.W3).toNat
def gate (p : Par) (a : BitVec 256) : Nat := f1 p a / p.BASE * p.Q3 + f3 p a / Par.MID
def ok (p : Par) (a : BitVec 256) : Prop := f1 p a < p.Q1 * p.BASE ∧ f2 p a < p.Q2 * Par.MID ∧ f3 p a < p.Q3 * Par.MID ∧ gate p a < p.K * p.T
instance (a : BitVec 256) : Decidable (ok p a) := by unfold ok; infer_instance
def v1 (p : Par) (a : BitVec 256) : Nat := raw p a / 2 ^ 18 % 2 ^ p.T1 + 2 ^ p.T1 * (f1 p a % p.O1)
def v3 (p : Par) (a : BitVec 256) : Nat := raw p a / 2 ^ (18 + p.T1) % 2 ^ p.T3 + 2 ^ p.T3 * (f1 p a / p.O1 % p.O3)
def fts (p : Par) (a : BitVec 256) : Nat := raw p a / 2 ^ (18 + p.T1 + p.T3)
def leafBit (r : Nat) : Nat := if r < 2 then 6 + 4 * r else 14 + 3 * (r - 2)
def word (p : Par) (a : BitVec 256) (r : Nat) : Nat :=
  if r = 0 then fts p a / 2 ^ 52
  else if r = 1 then fts p a / 2 ^ 61
  else if r < 8 then f2 p a / 255 ^ (r - 2)
  else if r < 14 then f3 p a / 255 ^ (r - 8)
  else f1 p a / (p.O1 * p.O3)
def choice (p : Par) (a : BitVec 256) : Choice where
  u := Fin.ofNat 64 (fts p a)
  lf r := ⟨fts p a / 2 ^ leafBit r.val % 2 ^ roundL r.val, Nat.mod_lt _ (by positivity)⟩
  wd r := Fin.ofNat _ (word p a r.val)
theorem part_lt {r o x y : Nat} (hr : 0 < r) (ho : 0 < o) : x % r + r * (y % o) < r * o := by
  have h1 := Nat.mod_lt x hr
  have h2 : r * (y % o + 1) ≤ r * o := Nat.mul_le_mul_left _ (Nat.mod_lt y ho)
  rw [Nat.mul_succ] at h2; omega
theorem v1_lt (h : p.OK) (a : BitVec 256) : v1 p a < p.Z1 := by
  obtain ⟨-, -, -, -, z, -, -, -, o, -⟩ := h; rw [z]; exact part_lt (Nat.two_pow_pos _) o
theorem v3_lt (h : p.OK) (a : BitVec 256) : v3 p a < p.Z3 := by
  obtain ⟨-, -, -, -, -, z, -, -, -, o, -⟩ := h; rw [z]; exact part_lt (Nat.two_pow_pos _) o
def pos (h : p.OK) (a : BitVec 256) : Pos p where
  lf0 := ⟨raw p a % 512, Nat.mod_lt _ (by decide)⟩
  lf1 := ⟨pick p.D1 (v1 p a), pick_lt (v1_lt h a) h.2.2.2.2.2.2.1⟩
  lf2 := ⟨raw p a / 2 ^ 9 % 512, Nat.mod_lt _ (by decide)⟩
  lf3 := ⟨pick p.D3 (v3 p a), pick_lt (v3_lt h a) h.2.2.2.2.2.2.2.1⟩
def dec (h : p.OK) (a : BitVec 256) : Option (Good p × Nat) := if ok p a then some (⟨pos h a, choice p a⟩, gate p a % p.T) else none
def decT (h : p.OK) (tgt : Nat → Nat) (a : BitVec 256) : Option (Good p) :=
  match dec h a with
  | some (g, c) => if c = tgt g.pos.lf3.val then some g else none
  | none => none
def ansRad (p : Par) : List Nat := [2 ^ 64, 2 ^ p.R1, 2 ^ p.W1, 2 ^ p.R2, 2 ^ p.W2, 2 ^ p.R3, 2 ^ p.W3]
def rRad (p : Par) : List Nat := [2 ^ 64, 2 ^ p.R1, 2 ^ p.R2, 2 ^ p.R3]
theorem decode_ans (h : p.OK) (a : BitVec 256) : decode (ansRad p) a.toNat = [(a.extractLsb' 0 64).toNat, (a.extractLsb' 64 p.R1).toNat, f1 p a,
    (a.extractLsb' 128 p.R2).toNat, f2 p a, (a.extractLsb' 192 p.R3).toNat, f3 p a] := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have e1 : 64 + p.R1 + p.W1 = 128 := by simp only [Par.W1]; omega
  have e2 : 128 + p.R2 + p.W2 = 192 := by simp only [Par.W2]; omega
  simp only [ansRad, f1, f2, f3, decode, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, e1, e2,
    Nat.pow_zero, Nat.div_one]
def mk (p : Par) (R F1 F2 F3 : Nat) : BitVec 256 := BitVec.ofNat 256 (encode (ansRad p)
  [R % 2 ^ 64, R / 2 ^ 64 % 2 ^ p.R1, F1, R / 2 ^ 64 / 2 ^ p.R1 % 2 ^ p.R2, F2, R / 2 ^ 64 / 2 ^ p.R1 / 2 ^ p.R2 % 2 ^ p.R3, F3])
theorem raw_enc (a : BitVec 256) : raw p a = encode (rRad p) [(a.extractLsb' 0 64).toNat, (a.extractLsb' 64 p.R1).toNat, (a.extractLsb' 128 p.R2).toNat, (a.extractLsb' 192 p.R3).toNat] := by
  simp only [raw, rRad, encode, Nat.mul_zero, Nat.add_zero]
def rawRad (p : Par) : List Nat := [2 ^ 9, 2 ^ 9, 2 ^ p.T1, 2 ^ p.T3, 2 ^ 6, 2 ^ 4, 2 ^ 4, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 3, 2 ^ 2, 2 ^ 9, 2 ^ 9]
def f1Rad (p : Par) : List Nat := [p.O1, p.O3, 255]
def midRad : List Nat := [255, 255, 255, 255, 255, 255]
def rawDig (g : Good p) (x1 x3 : Nat) : List Nat :=
  [g.pos.lf0.val, g.pos.lf2.val, x1 % 2 ^ p.T1, x3 % 2 ^ p.T3, g.ch.u.val, (g.ch.lf 0).val, (g.ch.lf 1).val, (g.ch.lf 2).val, (g.ch.lf 3).val,
   (g.ch.lf 4).val, (g.ch.lf 5).val, (g.ch.lf 6).val, (g.ch.lf 7).val, (g.ch.lf 8).val, (g.ch.lf 9).val, (g.ch.lf 10).val,
   (g.ch.lf 11).val, (g.ch.lf 12).val, (g.ch.lf 13).val, (g.ch.lf 14).val, (g.ch.wd 0).val, (g.ch.wd 1).val]
def f1Dig (g : Good p) (x1 x3 : Nat) : List Nat := [x1 / 2 ^ p.T1, x3 / 2 ^ p.T3, (g.ch.wd 14).val]
def f2Dig (g : Good p) : List Nat := [(g.ch.wd 2).val, (g.ch.wd 3).val, (g.ch.wd 4).val, (g.ch.wd 5).val, (g.ch.wd 6).val, (g.ch.wd 7).val]
def f3Dig (g : Good p) : List Nat := [(g.ch.wd 8).val, (g.ch.wd 9).val, (g.ch.wd 10).val, (g.ch.wd 11).val, (g.ch.wd 12).val, (g.ch.wd 13).val]
theorem words_iff (a : BitVec 256) (g : Good p) (x1 x3 : Nat) :
    (decode (f1Rad p) (f1 p a) = f1Dig g x1 x3 ∧ decode midRad (f2 p a) = f2Dig g ∧ decode midRad (f3 p a) = f3Dig g) ↔
      f1 p a % p.O1 = x1 / 2 ^ p.T1 ∧ f1 p a / p.O1 % p.O3 = x3 / 2 ^ p.T3 ∧
        ∀ r : Fin 15, 2 ≤ r.val → word p a r.val % roundN r = (g.ch.wd r).val := by
  rw [forall_fin15]
  simp only [f1Rad, midRad, f1Dig, f2Dig, f3Dig, decode, Nat.div_div_eq_div_mul, List.cons.injEq, and_true]
  norm_num [word, roundN]
  tauto
theorem card_pick {D N lf : Nat} (h : lf < N) : ((Finset.range (5 * D + 6 * (N - D))).filter fun v => pick D v = lf).card = lw D lf := by
  unfold lw pick
  by_cases hd : D ≤ lf
  · rw [if_pos hd, show (Finset.range (5 * D + 6 * (N - D))).filter (fun v => (if v < 5 * D then v / 5 else D + (v - 5 * D) / 6) = lf) =
      Finset.Ico (5 * D + 6 * (lf - D)) (5 * D + 6 * (lf - D) + 6) from ?_, Nat.card_Ico]
    · omega
    · ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; split_ifs <;> omega
  · rw [if_neg hd, show (Finset.range (5 * D + 6 * (N - D))).filter (fun v => (if v < 5 * D then v / 5 else D + (v - 5 * D) / 6) = lf) =
      Finset.Ico (5 * lf) (5 * lf + 5) from ?_, Nat.card_Ico]
    · omega
    · ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; split_ifs <;> omega
def idxOf (p : Par) (a : BitVec 256) : Nat × Nat × Nat × Nat := (v1 p a, v3 p a, f2 p a / Par.MID, gate p a / p.T)
def ansOf (g : Good p) (t : Nat) (x : Nat × Nat × Nat × Nat) : BitVec 256 :=
  mk p (encode (rawRad p) (rawDig g x.1 x.2.1)) (encode (f1Rad p) (f1Dig g x.1 x.2.1) + (f1Rad p).prod * ((x.2.2.2 * p.T + t) / p.Q3))
    (encode midRad (f2Dig g) + midRad.prod * x.2.2.1) (encode midRad (f3Dig g) + midRad.prod * ((x.2.2.2 * p.T + t) % p.Q3))
@[irreducible] def idxSet (g : Good p) : Finset (Nat × Nat × Nat × Nat) :=
  ((Finset.range p.Z1).filter fun v => pick p.D1 v = g.pos.lf1.val) ×ˢ ((Finset.range p.Z3).filter fun v => pick p.D3 v = g.pos.lf3.val) ×ˢ
    Finset.range p.Q2 ×ˢ Finset.range p.K
theorem card_idxSet (g : Good p) : (idxSet g).card = g.pos.slot * p.MULT := by
  rw [idxSet, Finset.card_product, Finset.card_product, Finset.card_product, card_pick g.pos.lf1.isLt, card_pick g.pos.lf3.isLt,
    Finset.card_range, Finset.card_range, ← Nat.mul_assoc, Pos.slot]
def plain0 : List (List Nat) := cwList [4, 6, 8, 8] 8
def plain1 : List (List Nat) := cwList [6, 6, 7, 5] 9
def plain : List (List Nat) := cwList [8, 8, 6] 9
def plain14 : List (List Nat) := plainWords 14
def r0Tab : List Nat := (List.range 141).flatMap fun i => List.replicate (wt0.getD i 0) i
def r1Tab : List Nat := (List.range 176).flatMap fun i => List.replicate (wt1.getD i 0) i
def midTab : List Nat := (List.range 47).flatMap fun i => List.replicate (wtM.getD i 0) i
def r14Tab : List Nat := (List.range (plainN 14)).flatMap fun i => List.replicate (wt14.getD i 0) i
def plainNo (r k : Nat) : Nat :=
  if r = 0 then r0Tab.getD k 0
  else if r = 1 then r1Tab.getD k 0
  else if r < 14 then midTab.getD k 0
  else r14Tab.getD k 0
def rankIndices (n : Nat) (wt : List Nat) : List Nat :=
  (List.range n).flatMap fun i => List.replicate (wt.getD i 0) i
private theorem rankIndices_spec {n m : Nat} {ws : List (List Nat)} {wt : List Nat}
    (hn : ws.length = n) (hw : wt.length = n)
    (hm : ((ws.zip wt).flatMap fun p => List.replicate p.2 p.1).length = m) :
    (rankIndices n wt).length = m ∧ (∀ k < m, (rankIndices n wt).getD k 0 < n) ∧
    ∀ k < m, ws.getD ((rankIndices n wt).getD k 0) [] =
      ((ws.zip wt).flatMap fun p => List.replicate p.2 p.1).getD k [] := by
  have ez : ws.zip wt = (List.range n).map fun i => (ws.getD i [], wt.getD i 0) := by
    refine List.ext_getElem (by simp [hn,hw]) fun i h1 h2 => ?_
    have hi : i < n := by simpa [hn,hw] using h1
    rw [List.getElem_zip, List.getElem_map, List.getElem_range]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi.trans_eq hn.symm),
      List.getElem?_eq_getElem (hi.trans_eq hw.symm), Option.getD_some]
  have e : ((ws.zip wt).flatMap fun p => List.replicate p.2 p.1) =
      (rankIndices n wt).map fun i => ws.getD i [] := by
    rw [ez, List.flatMap_map, rankIndices, List.map_flatMap]
    simp only [List.map_replicate]
  rw [e, List.length_map] at hm
  refine ⟨hm, fun k hk => ?_, fun k hk => ?_⟩
  · have h := List.getElem_mem (l := rankIndices n wt) (hk.trans_eq hm.symm)
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hk.trans_eq hm.symm),
      Option.getD_some, (List.mem_replicate.mp he).2] using
        (show (rankIndices n wt)[k] < n from ((List.mem_replicate.mp he).2.trans_lt (List.mem_range.mp hi)))
  · rw [e]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (hk.trans_eq hm.symm), Option.getD_some, Option.map_some]
theorem r0Tab_spec : r0Tab.length = 512 ∧ plain0.length = 141 ∧ (∀ k < 512, r0Tab.getD k 0 < 141) ∧ plain0 = plainWords 0 := by
  have h := rankIndices_spec (wt := wt0) (plainWords_length 0 (by decide)) (by decide +kernel)
    (words_length 0 (by decide))
  exact ⟨h.1, plainWords_length 0 (by decide), h.2.1, rfl⟩
theorem plain0_digits : ∀ k < 512, plain0.getD (r0Tab.getD k 0) [] = digitsOf 0 k :=
  (rankIndices_spec (wt := wt0) (plainWords_length 0 (by decide)) (by decide +kernel)
    (words_length 0 (by decide))).2.2
theorem r1Tab_spec : r1Tab.length = 512 ∧ plain1.length = 176 ∧ (∀ k < 512, r1Tab.getD k 0 < 176) ∧ plain1 = plainWords 1 := by
  have h := rankIndices_spec (wt := wt1) (plainWords_length 1 (by decide)) (by decide +kernel)
    (words_length 1 (by decide))
  exact ⟨h.1, plainWords_length 1 (by decide), h.2.1, rfl⟩
theorem plain1_digits : ∀ k < 512, plain1.getD (r1Tab.getD k 0) [] = digitsOf 1 k :=
  (rankIndices_spec (wt := wt1) (plainWords_length 1 (by decide)) (by decide +kernel)
    (words_length 1 (by decide))).2.2
theorem midTab_spec : midTab.length = 255 ∧ plain.length = 47 ∧ (∀ k < 255, midTab.getD k 0 < 47) ∧ plain = plainWords 2 := by
  have h := rankIndices_spec (wt := wtM) (plainWords_length 2 (by decide)) (by decide +kernel)
    (words_length 2 (by decide))
  exact ⟨h.1, plainWords_length 2 (by decide), h.2.1, rfl⟩
theorem plain_digits : ∀ k < 255, plain.getD (midTab.getD k 0) [] = digitsOf 2 k :=
  (rankIndices_spec (wt := wtM) (plainWords_length 2 (by decide)) (by decide +kernel)
    (words_length 2 (by decide))).2.2
theorem r14Tab_spec : r14Tab.length = 255 ∧ plain14.length = plainN 14 ∧ (∀ k < 255, r14Tab.getD k 0 < plainN 14) ∧ plain14 = plainWords 14 := by
  have h := rankIndices_spec (wt := wt14) (plainWords_length 14 (by decide)) (by decide +kernel)
    (words_length 14 (by decide))
  exact ⟨h.1, plainWords_length 14 (by decide), h.2.1, rfl⟩
theorem plain14_digits : ∀ k < 255, plain14.getD (r14Tab.getD k 0) [] = digitsOf 14 k :=
  (rankIndices_spec (wt := wt14) (plainWords_length 14 (by decide)) (by decide +kernel)
    (words_length 14 (by decide))).2.2
theorem mid_round {r : Nat} (h : 2 ≤ r ∧ r < 14) : words r = words 2 ∧ plainWords r = plainWords 2 ∧ roundN r = 255 ∧ plainN r = 47 := by
  have : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem digits_plain {r k : Nat} (hr : r < 15) (hk : k < roundN r) : plainNo r k < plainN r ∧ digitsOf r k = plainDigitsOf r (plainNo r k) := by
  unfold plainNo
  by_cases h0 : r = 0
  · subst h0; rw [if_pos rfl, digitsOf, plainDigitsOf, ← r0Tab_spec.2.2.2]
    exact ⟨r0Tab_spec.2.2.1 k hk, (plain0_digits k hk).symm⟩
  · rw [if_neg h0]
    by_cases h1 : r = 1
    · subst h1; rw [if_pos rfl, digitsOf, plainDigitsOf, ← r1Tab_spec.2.2.2]
      exact ⟨r1Tab_spec.2.2.1 k hk, (plain1_digits k hk).symm⟩
    · rw [if_neg h1]
      by_cases hm : r < 14
      · obtain ⟨e1, e2, e3, e4⟩ := mid_round ⟨by omega, hm⟩
        rw [e3] at hk
        rw [if_pos hm, digitsOf, plainDigitsOf, e1, e2, e4, ← midTab_spec.2.2.2]
        exact ⟨midTab_spec.2.2.1 k hk, (plain_digits k hk).symm⟩
      · have h14 : r = 14 := by omega
        subst h14; rw [if_neg (by omega), digitsOf, plainDigitsOf, ← r14Tab_spec.2.2.2]
        exact ⟨r14Tab_spec.2.2.1 k hk, (plain14_digits k hk).symm⟩
def wtAt (U ow r : Nat) : List Nat :=
  if r = 1 then
    if U = 16 then (if lane1 ow < 3 then wt1Syn else wt1) else wt1Wide
  else roundWt r
def plainNoAt (U ow r k : Nat) := (rankIndices (plainNAt U ow r) (wtAt U ow r)).getD k 0
theorem digits_plainAt (U ow : Nat) {r k : Nat} (hr : r < 15) (hk : k < roundN r) :
    plainNoAt U ow r k < plainNAt U ow r ∧
      digitsAt U ow r k = (plainWordsAt U ow r).getD (plainNoAt U ow r k) [] := by
  have hw : (wtAt U ow r).length = plainNAt U ow r := by
    unfold wtAt plainNAt roundWt plainN
    split_ifs <;> decide +kernel
  have e : wordsAt U ow r = ((plainWordsAt U ow r).zip (wtAt U ow r)).flatMap
      fun p => List.replicate p.2 p.1 := by
    unfold wordsAt plainWordsAt wtAt capsAt
    by_cases h : r = 1
    · subst r; split_ifs <;> rfl
    · rw [if_neg h, if_neg h, if_neg h]; rfl
  have h := rankIndices_spec (plainWordsAt_length U ow r hr) hw
    (m := roundN r) (by rw [← e]; exact (wordsAt_ok U ow r hr).1)
  rw [digitsAt, e]
  exact ⟨h.2.1 k hk, (h.2.2 k hk).symm⟩
def p60 : Par := ⟨26, 9, 0, 992, 960, 412, 312, 7, 39, 4, 135, ShrincsGolfCandidate.S2769.HMSG_T⟩
theorem ok60 : p60.OK := by decide +kernel
end ShrincsGolfCandidate.CodeW.Dig
