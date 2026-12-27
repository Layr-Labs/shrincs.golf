import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.S2795.PairLaw4
import ShrincsGolfCandidate.S2795.PathStart
import ShrincsGolfCandidate.Match.CodeWTA
set_option debug.skipKernelTC true
set_option Elab.async false
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
theorem dig_le : ∀ (w : Wd) (j : Fin 3), dig w j ≤ cp j := by decide +kernel
def Tc (a b c : ℕ) : ℕ := (univ.filter fun w : Wd => dig w 0 < a ∧ dig w 1 < b ∧ dig w 2 < c).card
def pbn (a b c : ℕ) : ℕ :=
  (if 8 < a then 4 * Tc 9 9 7 else 0) + (if 8 < b then 2 * Tc a 9 7 else 0) + (if 6 < c then Tc a b 7 else 0)
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]
proof_archive 3968 "tVdLb9tGEL77V8zNJKoolXyz6+YS9BS5BXoo4EAgKGrpXYUiBXIlS30ABRoEzrVozrkUaAr03nt+in5JZ2Z3uUua7iNtD4aW+5id+Wbm+9ZlVWbVerPV6aIQsBQ56HQL0QzO4TNVNkLDdQxRgZ/PRJrjsMbhNRxf/egmdjgx44mvlvi5MifhLMbB8eUbOL88AVA5RMe7H0DR5hGkN7UQsIKC7KkYjne/wPvf7DSa+AgmsVuk1Xf49z3srRfh+T3fPHDWLPCdI0A7cIlTWooSvQHINsA7QRSNgG2pduNmu4F8WxoX4fJT8nnQIbYCS3VDseNnYOjjE1yrarEmFJMs3fxnSFJWZuhBDTu88Pj6Zx/C+SUsDhjVtsyrYkk78aPZFEonKm9w/P53EPs001CIpM4LM1OLXJXCukbBJ5h/E39C0T9JGKjQTmDpKqUzWYaHEvqFCPEgCwkk8f2tX4u64tUWn6zaJf+y0m7xkweS5sdXVSnWG32w5RLkvUAATdar3XWL4i1a+onrajXibN4inp/0gO5hSwbwq76F52m5RFhyjCrXIOc0axDNqzotiiSrypv6lBFdtXgOpwhulZYg805iyHaVJ7reCjwLEcFYaAab5hHMEHKDeZ2ljWjQkrF4fPsOMZAT/Jse3/4K35o7gtx8Xo9VWQQb7QTvH9haey8RAls77NWGwJjzkc22kXBVaUi1uxDBaDCSTFe1s1qrUtcVssJ9JycmGt4m050AeUaJkPl4gvmUE7vaIm5MrMU6oUamvD9JnP+8DX1VebKpEJqzeTvty7OHq5yOa9FUxU6Y7FIOJeUQk3QW+FYtdIr9idfvkZJGsBhBRiEYX6ftRX4fRarclgkSUgqLnj/potnWS9wGUYbs0oPL2HhEgPkIfSER4hNbTlPv6ECymdlM667GqnmGB6cjl2RTbILxMNBQUvyFrUnn7MQcKStNB6jbiQZITaoXX0KkHZMZTn75hht971vdtfI5fFFXGyMZ3Jnu4IiMBLxnST/qCMGwiOxjoy/RsEIEnQ+ruMPfVAsfTk9DQUuatJSjezzuSCpy6/cYnxxk0uItCg3dQcQl3/o4i0cMuW7FijWKEbDJM7i2Z8e5KrSoPVGFfqE1RNRoL514WqBd9M1J+TeKQXj8mL15DbPvvNY66uQOfiEOQeRDkYWB8RvhrxL+N14OYdjRsJa7EnBSbsrAVsyQBx8ERtyigU8hbuQVjxeHxFI2VXp4nev7Rq03UJXFAZ5Lgg7lIMEpz7Y9UenygRcWRyMdcclTerREiwNUa3GTxk70mTRbwmm52a8N6ozqaEyHJyJkCBUjfUsVLlpv5JSrbw9yH7w8bCw+/qeFIXlTsJ7wLSooyHMmwH1w/AHqzfky8mcf8LSjYNxtDjDx81uQArBGZmiEQiHYSFmkml/Yg3JPJGkvCkD3WmneWWH27oujPWXwl4F3Xu7MOw39smPJHxhW1FV08iO2cSiDLTvIE6edM7XNASqS2RiHGfdaTPDh3ZGX2/iio7CKs6ClahwsNO5aeiAtp3g/wfrPkn7h00YiTCEHtwVJVd3M9HRVoq6SIwoehfXX6yXVDcSVN1X39IHV7gM4xFLYpr/sPOYLCkur5rBes2Ig6fsWPemUQvhIdPUoWkDc/yAt18aDtUNjJ+RAJEOzSb9aers8jN07//yZetJpaBSFkXsuYyLvJdfyXLcAXNpZ56iJuu3TSamvCPMyu+g0uAGCNS/FH9vvdmZBM+3B/8/wHw=="
end
end PWS
end
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
section
attribute [local instance 10] Classical.propDecidable
proof_archive 3310 "xVbNjtxEEL7nKeqGvVijaY+UsNlMUABxAgkJpChCI8sz0/5hPbaxPTsze8ohQskRBOIFInHhzj28yT4JX5fb7d9Z9oLYlXZd1dVfVX9VXV1VJLNC7qjc77w43ZKV01N6uaW7n36hb4ost8nyaU0baO/e/AYpUl9vX9PBoZwOsPuVtnGIrzk9Ix9Lf2hZQF53ZBfyxqanjwg/d29/Vgja48GmJX23Ie1pSesTrPZpkCVb6PFdHOj7jV9svSBOKlmsoMr3ZeRt/LJSyzKIU8mH2GRpWFARJBTsU7j1aPmcPvVgtD4pc1lSdMAZ4BW6D38xNOLwKugRUeDlWUkWznmwZ7scSnvVNwwaw1SG7CT6SPkAqtlVQIdtlSY3O6ReIv2ArAqev4xTWjDBNaMJHaH9Cus2c9syk11/SxWpdcUQExcH5IeFlEBQenhIyQJ1QJ7b6q/gvy5DvXlvk0xK2e5yO7ugfIycwHga5kkPYl7/5yA6YYg+4CcMKIaAl9NgZHbM2x2XY2tTEpF/I2nLcp1d8I7qArmqAI2BmDYQxsCdNnBhUMZIepYmJxRc7tDXflXExxmqqvRu/MS7lUU21mapHClX5FcqVkSzdRvPPsfuh3NFm1EucNxuVlVtdPPFWyB65X4DSn9QCmTYWp8o28nQtw2Sa5DcAZI4iySmkLLr9p53ypDvu6WSSnfv3iN5Awc2X3ir61JZtB1ClQMb6UJSWGIaa0hDD9sdYIu68EbYLmM/HlHayosR9mKA7da3BNjdquGCNF0KHLGomgQu+CzICj9J0K5SptqhhypXDMNVyAXoz1dNTm51SgYt2iFLJ+rDn8TNlHvLuMOae4Oupk6g2qX8kUu62yzrHsetrNc1B1VaN0UOLOL7hDKOFhx9reRbiIqMXMOM7q7Roj6lPPqbyjw9nv7tMMybsuvVlSYkEg7gHA2gEVUbrhVtrIN70I31nrBcTX6exJUXByUd4iqiiJXqAWhfmcl4+ZUx54cX9JmDVvUPUveX9jQOVcVeeliC28ChwEffa0X1wSq9/6q+rE1cNY23JpSIo0G+LAtPSPuOzVz8is5lh3d7wKPb51EYHkXLY5cy8R9QdtVK4v8k0J0gUAwIFEMCmZAJOh5OxnkqOtJcE/NvtDyYiPM0iBENfRLs3pyD050bc5ohx3rVPO/1uJPrFfr7d/S1weyTw1c+w2t3wQOGEpdQ87jwqp4PRDMcTc5BFzD7mPJ1OjUj6blCd+3qlMuZSk9eZBgIIZneK3XvbUY1Z3JQs46Ookk0HyZsszAVOwjXjfkIwvkklopit0/qErFn5Wm3m1WFn2I05Qn3RRGShZxdYBX+mwGTn2nb1nOMp87FZ9CvFFiAEMpU4s2Jb+X9o+OSXgzm7Ht2Pml3fXbO8rJr9fnY6rJv8UWbGc7KPo1vPBmHUaWOpB7Muksl9OzquX4huFmtaoW5hEoq4jR89A8="
variable {Z : Type} [Fintype Z] [DecidableEq Z]
proof_archive 3123 "nVbbbuREEH3nK4q39q6ZzUxW2ixLFiFBnhhlpSCtkmiwbE973MG3+DKTCCEhgaLs0wIC8QN55CvgT+ZLONVt93gugYE8xO2q6rqcOlWeOpZ5KVMK8yarSYzpYzpRWSVrunBIJHj9UvoRjuc4Ln98wGmmT7/R8u6XHU+2iA/Y5P57Cih0aUbDAz7RMR2wctgqfaP0WW2UHxD+RDyyBoExCOjIXGb5z1TieaHDcW6uls0hG2vZ2ylfErXfQJDAeK7D9t+HG+8jh57o2ETn9DWJJlPzQaSSWpYUNRkpOn4NQzwocQahX07pWNtzZB//76n0s5lEJSabYIcs7MmOXMqatrTQxhbiq7ATIZGnVASZeXeQ1dgEfkInZySipFMItKu+LaTRXtBHraFD58DrmIJbeI/9uaSw6wpKdmkNH1q+e6CXbM7lsggFw8IL/WJlZR0NH3M03MvR0DoaPeZopB29+BdHIziqVFp45YIue3ZpHgBcsBBcA5uEQOlQOYMa8FckglvK8jL1siZFAi91rOGB47DlcC9Lw1SBAh63fqGtjxzHpapJvbRJJl3h1aItXGRmmLiPOIkVrR19Eh2nna0xM6wqW/q7W1zMXDrRgPgtWWmXybqP7kILewYB4NQUImKQuZAwz2YllaCggdxjG6NIU9eeuFh9ZaFPMlKZpO37PhBhB596+9kHFAf/xT6kOFyzT2Xq6fIn5NccHP7isM8kdMrzqyoP0R47pYz33U/EOgThkCYOkznBuqzN5qRD2yiA+OGl7/ISC23n47rt/BUIT1eaImGBw1MMTwv7lQGdUBHoXskKkk9evdYJ0mUNd8VEC/JUzvw2/inTZ2zpQ3/93mPNQ+e6YNfL+/ekXBIqm5LIvzlDIgmJgpQzGLZP3oikIivF4qM6lhnWkkwqLDWnDXuSc9xvFT17hv24vH9H4+82ONwLX3J4HZYhmGoqdqvMpT//0MjcaPHnCUJOmZk/cLJm+950i3rPNd2hLrtxW/90YOr63w20WOe2vRp9Dcemzmy7YKfOLLDwf3xY0ElhdUgYxc/RBI4CsNdurW/HdkwNzVjH6zKRNiWQvbaDzFxG0p6fTQ2x7QsfVITWV3G+wHAv7361hO0VaKjLFG7jGr8YgUGUl36SeEzfqgnR2H2Fk1crjvucDw/hxFnlFLvreeKy2wYv8oUXq7pyqSjzqVcViappPNFa7TTPklu6PEXg3N205qmeqqouVbB1I0pQuJGWKpv1F4U00G1udzli9LvvMmvldaPmJL7gx6BQ+vlGnTUBW7xBBr2WK03/saNb62m+Qqrpar46dpDE9g+fU9qPOj1X13u4usYKWHd2zSvCZoJl225XOXLXKtfw8tukD9zGJu1ELZAugRdSzbKVKx4NWGu8+OtSJBu6MJfrO9l04vAfO+GXZb5g+E1DcPiMJQBBGPA74Mm+8k493QBvB1KAR2Nld+4Kod3o8LdIHvawkIcrPj3nKtg+yvTvhOOOHkX7+9xse7tcu51eIJnC7vJi1x5vI+YLnsB0B6g6secwkzd+qI9/Aw=="
end
end PWS
end
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset
open P512L hiding TT ckT cka gt lawC pb pt pts sT
open PWL
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean)
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac fN_eq f1_eq f2_eq f3_eq get_tab get_mp get_lt get_eq
  ac_eq fo_eq sumR)
theorem frac_card {p : Wd → Prop} [DecidablePred p] : (univ.filter p).card ≤ 255 := (card_le_univ _).trans_eq card_wd
theorem Tc_le (a b c : ℕ) : Tc a b c ≤ 255 := frac_card
theorem WL_list : (List.finRange 255).map (fun w : Wd => (dig w 0, dig w 1, dig w 2)) = WL := by decide +kernel
theorem WL_eq : (univ : Finset Wd).val.map (fun w => (dig w 0, dig w 1, dig w 2)) = (WL : Multiset (ℕ × ℕ × ℕ)) :=
  congrArg (fun l : List (ℕ × ℕ × ℕ) => (l : Multiset (ℕ × ℕ × ℕ))) WL_list
theorem Tc_WL (a b c : ℕ) : Tc a b c = (WL.map fun p => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum := by
  have h : Tc a b c = (((univ : Finset Wd).val.map fun w => (dig w 0, dig w 1, dig w 2)).map
      fun p : ℕ × ℕ × ℕ => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum := by
    unfold Tc; rw [card_filter, Multiset.map_map]; rfl
  rw [h, WL_eq]; rfl
private theorem TT_chk_0 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 0 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 0 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_1 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 1 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 1 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_2 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 2 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 2 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_3 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 3 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 3 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_4 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 4 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 4 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_5 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 5 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 5 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_6 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 6 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 6 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_7 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 7 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 7 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_8 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 8 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 8 []).getD b []).getD c 0) = true := by
  decide +kernel
private theorem TT_chk_9 : ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < 9 ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD 9 []).getD b []).getD c 0) = true := by
  decide +kernel
theorem TT_chk : ∀ a < 10, ∀ b < 10, ∀ c < 8,
    ((WL.map fun p => if p.1 < a ∧ p.2.1 < b ∧ p.2.2 < c then 1 else 0).sum == ((TT.getD a []).getD b []).getD c 0) = true :=
  fun a ha => match a, ha with
  | 0, _ => TT_chk_0
  | 1, _ => TT_chk_1
  | 2, _ => TT_chk_2
  | 3, _ => TT_chk_3
  | 4, _ => TT_chk_4
  | 5, _ => TT_chk_5
  | 6, _ => TT_chk_6
  | 7, _ => TT_chk_7
  | 8, _ => TT_chk_8
  | 9, _ => TT_chk_9
  | n+10, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 10 n))
theorem TT_eq {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 8) : g3 TT a b c = Tc a b c := by
  rw [Tc_WL, beq_iff_eq.mp (TT_chk a ha b hb c hc), g3, get_eq, get_eq, get_eq]
theorem TT_shape : TT.length = 10 ∧ ∀ r ∈ TT, r.length = 10 ∧ ∀ q ∈ r, q.length = 8 := by decide +kernel
noncomputable def gG (m B a b c : ℕ) : ℕ := if a < 10 ∧ b < 10 ∧ c < 8 then gt m B (Tc a b c) else 0
theorem G_eq (m B a b c : ℕ) : g3 (mp (mp (mp (gt m B))) TT) a b c = gG m B a b c := by
  unfold g3
  rw [get_mp (mp (mp (gt m B))) (d := []) (d' := []) rfl, get_mp (mp (gt m B)) (d := []) (d' := []) rfl,
    get_mp (gt m B) (d := 0) (d' := 0) rfl]
  unfold gG
  split_ifs with h
  · exact congrArg _ (TT_eq h.1 h.2.1 h.2.2)
  · have hz : get 0 (get [] (get [] TT a) b) c = 0 := by
      by_cases ha : a < 10
      · have h1 := TT_shape.2 _ (get_mem [] TT (TT_shape.1.symm ▸ ha))
        by_cases hb : b < 10
        · have h2 := h1.2 _ (get_mem [] _ (h1.1.symm ▸ hb))
          exact get_out _ _ (by rw [h2]; by_contra hc; exact h ⟨ha, hb, by omega⟩)
        · rw [get_out [] (get [] TT a) (by rw [h1.1]; omega)]; rfl
      · rw [get_out [] TT (by rw [TT_shape.1]; omega)]; rfl
    rw [hz]; rfl
theorem pb_eq {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 8) : pb a b c = pbn a b c := by
  unfold pb pbn
  rw [cond_ble, cond_ble, cond_ble, TT_eq (by norm_num) (by norm_num) (by norm_num), TT_eq ha (by norm_num) (by norm_num),
    TT_eq ha hb (by norm_num)]
  simp only [Nat.add_eq, Nat.mul_eq]
  congr 1
  · congr 1
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
noncomputable def zN (m B Y q a b : ℕ) : ℕ :=
  Nat.sub (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) 1) (frn q Y) a b)
    (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) 2) (frn q Y) a b)
theorem zp_eq (m B Y : ℕ) {q a b i : ℕ} (ha : a < 8) (hb : b ≤ q) :
    (zp (own (tab 8 fun S => fil S (pts (mp (mp (mp (gt m B))) TT) Y)) i) (frn q Y) a b : ℤ) =
      ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 8, ((get 0 (pt (mp (mp (mp (gt m B))) TT) Y x y z) i : ℕ) : ℤ) *
        ((Tc x y z * Y + pbn x y z) ^ a * FS (fl x y z) b Y) := by
  set G := mp (mp (mp (gt m B))) TT
  have hp : pts G Y = (List.range 800).map fun i => pt G Y (i / 80) (i / 8 % 10) (i % 8) := by
    unfold pts tab
    simp only [fN_eq]
    exact fo_eq _ _ _ |>.trans (by rw [List.foldr_cons_eq_append]; simp; intros; rfl)
  unfold zp
  rw [ac_eq, sumR, zero_add]
  have h1 : ∀ S ∈ range 8, ((Nat.mul (get 0 (get [] (own (tab 8 fun S => fil S (pts G Y)) i) S) a) (get 0 (get [] (frn q Y) b) S) : ℕ) : ℤ) =
      ∑ k ∈ range 800, if fc (k / 80) (k / 8 % 10) (k % 8) = S then
        ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) i : ℕ) : ℤ) * ((get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 : ℕ) : ℤ) ^ a * FS (Sb S) b Y
          else 0 := fun S hS => by
    rw [mem_range] at hS
    unfold own frn
    rw [get_tab _ _ hS, get_tab _ _ ha, get_tab _ _ hS, ac_eq, zero_add, get_tab _ _ (Nat.lt_succ_of_le hb), get_tab _ _ hS, fil_sum,
      hp, List.map_map, sumR, Nat.mul_eq, Nat.cast_mul, ← FS_nat hS, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have e0 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 0 = fc (k / 80) (k / 8 % 10) (k % 8) := rfl
    simp only [Function.comp, e0]
    split_ifs
    · simp only [Nat.mul_eq, Nat.pow_eq]; push_cast; ring
    · simp
  rw [Nat.cast_sum, sum_congr rfl h1, sum_comm, ← sum800]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have k1 : k / 80 < 10 := by omega
  have k2 : k / 8 % 10 < 10 := by omega
  have k3 : k % 8 < 8 := by omega
  obtain ⟨f1, f2⟩ := fc_eq (k / 80) (k / 8 % 10) (k % 8)
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr f1), f2]
  have e3 : get 0 (pt G Y (k / 80) (k / 8 % 10) (k % 8)) 3 = Tc (k / 80) (k / 8 % 10) (k % 8) * Y + pbn (k / 80) (k / 8 % 10) (k % 8) := by
    rw [← TT_eq k1 k2 k3, ← pb_eq k1 k2 k3]; rfl
  rw [e3]; push_cast; ring
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]
proof_archive 1791 "zVQ7bxNBEO75FV/HLnIs3zVAwCmQIA2xKCKhJAqne+w9pPO9ds9gIyQKFIUOkKjTpIC/5V/C7O6dY5sEEtFgybrZmW++nZ2XSkXZiCkWE0/UYFM8wxF2sfz0neN9DWnlD2AHJL3ICikUjjlYTseXwo9JTKU1qXklhqHfRDjGGFJbtNOB1T3FI62pSSOx/HyJmmP3Hui3mMBeW/dYJrHTyZyoludf0ZDfMZZn38ytA6ObaXajex0NkChDww5DMOW3ZMnJa4YR3zw7W2eXczwwgYBieAPWFtlsGGe5Eg3itkCG8R4h6YOc2wB3xwjm5JP6M4FUH8OyLZThPALTXj4ChNqTJfsmMKvQ6bykGw2mQwRzyGxa4STZP+W99+8WE2NPvWXsYwlH+obzj/plA2ykwST9sY5Vc2gVcRDCC/3qCrUicm4icm5F5KyI3JuIXEP08C9Ebk8k1nm6nN6x0Bh3df6XXtkI1/BlsVeV1NQXPya+GubKk20YemXs5QKMKkJQPsB1NucPNtfYlhc/6Q5T57LI5zgRp/AV0lXzBWag+nGxk2X7E+VUJH4PrBytXVR6zO24sUxr6Ik0pmmwwrnX49wtXNSV4x3mWAxQtLdqe4OmQWIsoUUyAqsULZ3q6m8rwwl6eMjpcuPA4fQ7yRJhpyvkXXncLZ6umF1Ye3aqgTD1i0TAM5FGr0iwiK0gtHFyvdHQtEVc5hGIgGBFa3RrpdynHNva+1G0kk0TiNrTurIQp8aramVKYyHVEzRZkWy2BC0/2QbetM21MPX0IcqkarJggFSuGqZ5i5Pl2RdqBdqf+utu9dJ9Cp6x/3DdbqR9TBmnuj2vh6rxCwlGrb6enzjn5k1d9heT7uk2uQHlVufUDscv"
end
end PWS
end
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open Finset
open P512L hiding TT ckT cka gt lawC pb pt pts sT
open PWL
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_sum pack_lt pack_congr)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const)
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac fN_eq f1_eq f2_eq f3_eq)
proof_archive 1503 "pVTBbtNAEL3nK+aCZNNAidsi1BAuHIMKiEg5VM1qa+/WUWxv4nUal6oSQgjR0hNSLz1x4MhX8Cn+Et6skzhVe0DiYu/OzL55M/N2I6XpQ/i2T54NaZ+qL7dUff2B/42P7bvcTGm/R9W3TzRw7ps2dai6/IUtxw3cOtjbcztAeF4dd+vTNtt96pEd0KAVIZEN35OnV34Hx+hhQt6BLJ4m5iSg6voqwFFNI9qtrr9Xn68YyG8VsTK5ShlDmAkOO9aMCAQ9z0Al7pCg3is6PmsRxfJUkUKcFzSE7rNDFjD0EPTYlcH7/VX5G6fu25HWJVqmQqI1dnX5k57VAaRKGRYiNZEIpS3Ig8mk6kQidlAH+g5kOrexC+mSHqskEnacTruUmTwV2TxFzDzTJom4ZGzyBR2qNnHbdGJMLqLxqVAz/h11KddJ07CBSJhePcOXqPJ5240E606wZBmpcBwp2pqoPFPN2UQuXgs7VSGdpzSkYZ9mdRcu6LyP1Zsxl7Tx5Qb5F+TFcPJhWh/ro81FPlc+nVuSVLrZOCQvtlhap6SZjy33RoLdi7ozMFhn4QDLASW2ZbOVpXNvORs3FDZGV65CTMrB2MQUION9PAApzHtEQ98N3i1GLnIGGM/SE5I+fB0WRQlckIY6EBPsrvU+Ii+FS7JrEnGNUOOqsKU0lhNzjZAFxTDxVMlkyRkd6gMMrE06qH87+B2twpykoGcgyUSMtSZv+Y+Rpb4thbDzMBRG83xjC8YS55baCE0WieMEEhlrMTUWHlujdx5g0XiWlMOJ/IfgmmWwwRKUywfplf4dYlwxiGXqBP2OzYL+/HZallHketjD/dG5SZGi9OuEwTrhDid0ORTDo0pWPour6VKAMcTKXz8EHZbYfymg51RE9I+n3btxxzkC0jY1NkWPnKiGG0/J6o6Dade1a2oWAk1pEy/SeVJfeb7szYVn+9HqTejwyj06aFTrLw=="
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]
proof_archive 7112 "3VlLb+PWFd7Przg7k46qSkqCDmZGCdACxQCecRY1IGAGGoKmrkxi+JDJK1FWMkDQFsG0q6ZAu+gmQFGgKdB9u85P0S/pedxLXlKy64m7qg1Z5H2ce57fOec6L/KoyFZrHV6mChZqCboG7yU8gV8meaU0vPLBS/H1hQqX+Fji4yvYf/NHO7DBgZc8MFv4+Lz/7Z/gyfQRwEUEng7XOJlCCRsY+d33ce994j/SsSpKlcGyfBU8iA0vptfheZGrbKVvYP/+e/z8BpIBHpXAFFJkFXkEOqrhYIoM1c0bifIXH34Kk08/RYng8gY3rPNlkS541zpTYU7auohwoqzhdRSWi6BeDIAflkmqVTnHudW6ioMorDQ+R0V+VcKYdqhlkiuo1lkgg+UyheU6hxoCmH4GydKMe15UbAJXVTXE/lCXYV7B54HPG/FjuECFDZdFGaYpspAH1TqKBnDfwflTqJJs1bHETpXFQ23xwz+Rwp32OG6Q0a2aN9KS+tS18NhVXq6ueCQ+oYEYv4eTAdDCYJFs5o2IVxoJgJfBz+FC/Jfc+EqDjKBTJEv+HgFuyfFLpZXCkTeQ+XCKi95AdUF7DadoaVXhe53oGF+/4jOJB9IsvL7Scx4ldUNO4ySHYdg7D/WQZvBNhMp9tAlZ1/KbhnVQvIUvq0hclBWNXL+DLzOYwewMrkUMHDgjKyWVBs/5SxL679AuTOFX0RdnUEVkpwxfx7D/3d9QMLaFF89w6DEKeI2CUhy8gZ81Txk8gwl+z2gvkULOfgEND2eoMl2uFWnzRVjzKTiLqn67oBVnfqOxJNcoaQUhbEFBXF1DHFb4gXiLnhXgL3lEjEMvcTW54HMk6rlOZ5RAJMnoJenVW+fJZihxyKMJa9s43JCilI0E8XMkG4cbPPt5Rcp7/zWUAzykZG1UHarIxv7P/5YYT1VAZ0Bg9+c5MTay4EG7jbSNeEiLjEx4EORFTlZvtrPFkQAz0AmrATPlRtaAHZN4nCLd/fu/k349J3x8nFDis25QkeHYg0e0YMSqY2sD1Oj1bCRaS7yesoG9j/Ghgo9g8smtInGkkXrYoEacJ4cU3ZCmHxPWtM6GNf0cC+1SQvvy5ujsRmZjktEJczfiLWEdJ5UZz9YphpfahpFG21kz6NQ6AdFycgIJb9KBcLShMy8idAR2UzLk5U0gCBCHWyQTot62JDZO/fAvi/qOUEzi84C5q1ZpooNkWRm/5EHahVxbKDacrwpMkKiLIlNXoT+3epNQ8hD0voL9d98jwMbJ/rt/+GYeaYllpuLAq6IaZqsSwfGpUOqvQ3M9Yyfr7xDiyAChWgjrKsmv5CxDAhyCJAInqFY5RFsh7fGEQroOVw/RT0s2/2+JvxXQKtWxb5zPIdToRPvf/7URoxTSFLTG4YKiJD245YJvOBqh3uNRs9ccE48GbdA7RkS3vNOcHYNVF+JmnCNSzfk6KJY06Glhwm/2iacTxAfElF0g4h3Y2vUvRxl38NZYlLmrVioiFikDBPyCCUFwXKB8y9EQK9yQInzX+hh+e23RcADnG8nqbjD2M7IzhRhnTkq2P+qk8QQhj9z+I8rtrp0N3Z0pdXvbOcPs3397BL2/7aE3CoPMiSCJCIJqoXdBZ6vbugNGZokFIgLzLucGWbnWKPL0Bl7Xmqo6GznWeoJ55EpsY/Kswym0POU4+Vrqxo1YvZKxzk+Qvd058uHZYsA+vEE1+pjwQ/Aq+AmElG9WYfQWKwSPFexRUhlj6bdzckK1vsQihTO9OPHunAq0rFMHhORd4okmgxDhvuS7AZfXBPIydZNlj9z0gq1PZvLCbdW4yToGgD5g46az0eEq0YpYcjJQmzHjMWmCqpDSGZx8UPhbHukcdU2OJmCVqSzAnuFKMX57BrotU9u5QQXfRHgU01oSQorhxrwu6J1CqxcupOeH3occbAdAPhQuFvLA4sfPjQYxc1h3il5Im6FvVkoKtE7sTrkYrcRbbLfTrA1Q7QPojiQ4Elfzhv7sgH4LBVMTUuGd9JsurzMVFQoPetkctLNRi5lnh/FtSuUOThiHNx6EJmVr8l+NfgPxTAwRphHToKAnHAmOgUvQRRcHHMgXkCx+uQ7dG93Y4srJIF3MaJKFwEPNHnBs5hBTgL1ITHfaKPnUZbJ7cOs+Jq4qbRRP5TY+vsDPDKMbHYmqQCnjjCPJeaSswBbbtCzlqAvK5CrWNozacXl38E7WUZTkRZkF+RqbPcQcN8PeZ0ubNzk6Bc9OkPO00AGDoSf+wOpHr0ncPZyuKZ9at8rCJD9WViOW3qpeqdl3BnO3CLnKd1TOdNX4w6lO75foGoU9vF057jHkLQEpdv/NH7p4f2d7YX3I7mpahO6FjV2O01Kukc8Q/FOeo1ZAOj3UjS+0aD6sqiIaAO3h5WEeqXT/66/J79C4CMeJTjaJvvHbrkSND7BzJyNddpyEc9+oNjmILU2poN+iuqVI6yRiC89UHGa5mMIAZFuOP3v6mSNVr1ZHH6ZTsaY2RTLdycQn//viXTSOofgBqj8slh4d4J+t7e9b1t9RzDe2tF0nWksK6R9Rih9pYlG+/9emqF8wuaSO9zkOVot2wstqTTn/1trHuuVDTOE27XfZpzPvdlJUUXt9vJbwkwuZySdOA+BluCKkqSPXMsgfnxtkxYLdrpNNVo/ppEmLYZ2bHidjy5ltVdQv5lA8m/Kam7RVB2ae9bgVWh3IsHUQV0BOxubOg8qhVWeR3H97shwbBLoJ9zxnHw7L/ZpJzJw7uxhwgIQiqW9v19kaNm+vHjdVrC027J0s328OsyIvbrmXvYbrk+ZWtu71jrd8v5Or887daU13rXS/i+SI3+v+7eoJ1PLvF4L/9kaVO6bH1IcHbR81ps6C78zsQi+ujOQxUm72NKt7AuvwrbpL4Nk9L6KP3hDDmX9EWA6ersCy2jPseDjCTaVva+17aoHribYYOk60ITaVBb1gcxtSnA/1x0/ZdXIdB0woML9Hmri44kxhSgGLF7F4FarhmBitYf4D"
end
end PWS
end
section
namespace PWE
open P512E hiding Bd0 Bd1 MB S0 S1 S2 Th1 X0 X1 X1_nn X2 X2_nn bd0_ok bd1_ok run0_ok run1_ok start_ok
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_prod)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open P512S (Owner Leaf Pth clA clG clL shift cdv sc8)
open PWS (Tape pre load scr mom Bd instTape pre_nonneg)
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Th1 (I : Type) (k : ℕ) := (I → L16 × Om1) × (I → Tape k)
variable {k : ℕ} (ls : ℕ → ℕ) (L : ℕ → ℚ) (sc : ℚ → ℕ) (m : ℕ)
proof_archive 2573 "zVZNb9NAEL3nV7wbdgmRHSiqKsIBEaSioFZqKyEVkILjOFbtjXEcQouQekAIrkgIqWd+RO/cw3/IL+HN2nHs1P1IBYhD5N3Zmdl5896soobKGYbROOm+Dlz03D52mzAibGILs09fMfv4zYSRcJ+uAq469n2ufp1wuZMMcMhNnAekh4N8v9eNXHHRCbDZwsiJ+UMwwiGM/ljBR+sh1LttudbXuXyTH7EkCEzwokFNnavz+d+r85R11oAodlepEa8QYg0dXj7s9laJNCvg7do3gDc942ZvYDOq0HJCGTkbMEZOG831dfoNnyFCYjacbtyjfRCj59liQlComukaNstt2CbOG5smbotYSCTpTGNZTHU4l80qDv8MyIyv6+AwKoGkzFFRHS5uBmXXwnsFLy3+A4xJDuuJr6AEmJjyjZttPAFq4Zp6PS5l9fDzO7ZDazXmF7CGE+uWVOrrzFmDtJG1Jq5ZFoi1QiQIKS6I5niuGFYE0XaqmuKEzNPlAyKpAmLTXEzPquTzv/W8JMTV+2Wcb1imTFsrc6V2SYMe9ThgW1LlUcRLDggg4QpbL3Hw2HX8nrSy/Ub2BhlJZbMYxU7JcmqKkDKcC6cQT6HQ5ns3n9v9cqKLvtKynXgYpT2bfT65+C2ow5Bzv87h9PEA6zZbI25JuklDJEMlp3V9JoGqjnHodhWMnDfdVFLJrvp9hKTYyPWZPwXTM5MwW8yRDFw156NwDDcYuWD719AkaW3MvvzQWt9nhySnE+pCF8/uBq8W692i8Q4udqbxnr7yBZbD/Ixt6x+yrbz55F1NeQXVS7PqlYbVu+60FpnV7c7YLc6v8BsLvaWz8iyLz3HBJ1dHhTisTByTdHaha2NNMTMs68TSOqn2vEwyKcGF90CGvfG2yz8MyUR/s6eZjpf65WK5Opdf+w0="
variable {ls L sc m}
proof_archive 7433 "zVhbb9zGFX7XrzhvJuPNglzJruBUMZpENhR4YwOOAEOuQnC5s0vGvOyS3F3JhoE8FEHyVhQIUqAB8pKH9A+0eW7e3d9Q/ZJ+Z2Z4W3JXshUnkS8azpyZOfdzvsl9kaQioicDJ47J8B/QHbr46gtye2TRxdc/0ANyTTJmmD6iiy//Rhd/+QbfOZPJUYjRA/s2Rv/9AsNHuU/P8JGWG9SiX35/6s4Ek9zRFzwZ4I6IZpRTSDgjJdAeULQInTiJYzHF7cmqGqeiGDvFH5MiU/LumDt5IZD9ywr06id8fOrb2FVn3m4yz1RN3ifuvjMVFa/gsT8gQ+mbWa4tlMyPxraTPKMXc/qYYjpUvL2ENEcY3gvi/Hwm+p6bjsHNAc1Z+BgrMT4+hrQ/6tFNss2NKnixUscWSrjs98sdwo8RrvRpL05YIWDkJT3VLNHJKT39SHjB2B2F4nDO38ZQsZyJnE5q6u3JQzLJz7zXFOoE3GfqXtCckejhv5skJHG1MO5RuDqm8dSGCYzMO6TBrVsm7dMQxsAuGtM7ZNi36TNseocG+L07MOUhxgpTRhTENFRX7pt6h3IDUwmbJzMtbUaeIuiRfYv+CELmYlXNg2ULSj2+mlLZlkz6AVsw8yjMpB8paz+jY1OusbPJFVBUi5NFjEtHCJOD9+nYvicX5uDlmGwyPChqZIJARtHoHIJAtWkifdSfka89NSA/wJrvLgVlixET49fugE/AeA+mGp1TnKSREy8QXthekHu7TMFq2+U9xbQ/LKadZKiuqpYyCGRgGseYSuPSDF4Ek9QmcYAhTwiFs4iDJUdLnrpxJrlJV6WrSXLHS8SpWUqRSyFyMYPJjSP+OOLA/QeP1NVS/Q8jjopXf5cEjZS0D9UY8hRbiZ+KpUihsPdozF4t6OYzkcYiXFcOKzCdhOU/w9vVbPtgAbFpHPKph9qt2IIpPWf7IT0UDqy1Ax6wZjaourNIoZmuRbt5QObt1yKkaQhjku5JHtY4aDArne3xgN0RzlhP1maDpCObm7VsV8zrs1eslVXbDWRkNrncN/VFHG3+GQfc+wj/OtOOtEoSiSln+HVH4TJR7K0d5eAkXx7GwV7p0B9rHo+ZR0X9OaKPY07xd8ZJwzijd0l/IfI+N2WxUArhEGN6GYT8o2KBz0PwSyK5Hp895IIUyLIZsJw8A0WZtUDln2SUu7jq4vsfkcpHPfIuvv+njLkwc5bhlU7UJ2VBNKMkDs/p6RK16uzhKbk5ucgqXvuuG7gM/7wb+rosd3NhS1umFGp6jk3NVY+qLfJcv6ARkyAW0B7qIwKcfyUTXSmdNJgiNxmYx5yYk7GIhBvDcvE0lfpHba0rkzB0PDcTCDKkLGkEo8tDX/1kIkUeUFBu/M+/JbvBxJklvPv0PRJnrofbyymzn51HUccOLuprO9SU2mGq1IBDgjxYBvm5WSYwvxiUIt51zMIgSszBTnmddOO1T1O5wkjkrpOK8cIT+FrEkyQccyHYUVa4+PKvSLg9yvxkRR2BBDc1WhH3bhelSQft2CxCTF8wx9aO03hqT1rhz7S+eqDul8vm//713drBpzulp0BTWmdbXOau01I5XLSoCnDUOyRdiYyyfTMqfwom2nPsdc8p/YbQlsVdrZ4IM8FV/6C4oNbxqhSACxpLsvbw0rK1VBQhXuVUqm1f8Lc1g2d+KjO4Yi6lpQkjb8jWNZFa29AhReiUulpyJWvZUyhXUyE6SxO0Rex2j/00iL3sfhJOPnTjMfrAXPSH9u0/OIP93UH/oefdC1KxcsOwr7aK+QJF3rh830ePPkiD8VT0oZ5HuO9QbjxiXUulyuDrUcUQIhSVWIeEsGtOpWiiJE4qI911asGjCFKR5Wng5c5ENa9loTH+xFrgS5XQG8grr6/t2MxG5RDVnF+y5vlujBJvvE1vcJSNHdUh/xo3QbBsFga5E0yyHZnmVFLdVh86m51NeKp2Js5jf6gQltVAWPGUpleBWUwEWtYQYwlMDDAzxbItgRePBm+Ix6xrArJKAGEpAWiK+wqcZm7HaRUwW5OmxFvXB2v34S1WA6ztEXg9uQJesxiwTVFZ7DdDatb1oVo3HNNYzepclG7FoZy14JqFPnK3JtQ6XltRjr+ogVYDsHFuaTxeFO2pbPzQUQdmf+mGtApyHyBM79DPG0ybr2rr+RYIOHh9CIi0doc+SWIRzfJz2YKzB4ISbWQu0D5qdvhNoEqQUhJJSz9/izQJ4+iZ9USqRZWQhuFhfxKEuUhr8j9n+W1YGJpTIg6vhA+3MaOxYtk97LFNFE7cbeJE620DRRk8Q4aHYGFNbjYrUOHbRY58dwM2Wpfy05BFNV1ls1WHLC3EwuXDMqtmrHGEbsfe5AC5u1YuWoDU6kCkKko7MGgJSF6nZ21ggHb7ykkdDlx3feiXa81rYFzNlsYHnHzD1XENrRX4KopOa7O/RRvX6JV00uDIazd1TVWvI0Sv7Je2yNi9NW1uVUSHcx0oDDE2tHmdacjjX7Bg1frBDZ3CIgj839sDxKbQkTSOonHCXD22G7VxuPmJovPZwCqeDaw6S+Mb5dNhNg4mE8cdw5/5U8wd3Wpue5y8gihm/Z1Cstb1NNGJ0X95iH4Zch5sR86Dt42cr4mUWtCnUU83Y6DnHRhIZXt5a/P5S3tVMmQroS8v+iVjvRkwZaXlStWuUahPlX0eW/TE2qmesk4vB17D6riy4rWqY4tE9g/lbFrMtqpnWdFvcqi9LlT7jXm7Brgr+5xrcyehob0ODbuA4f8B"
end
end PWE
end
section
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PWE
open P512E hiding Bd0 Bd1 MB S0 S1 S2 Th1 X0 X1 X1_nn X2 X2_nn bd0_ok bd1_ok run0_ok run1_ok start_ok
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr pack_append pack_mod pack_div)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_mul_left umean_nonneg umean_sum)
open P512S (rl rl_congr rl_succ force3_eq pack_casting cdv)
open PWS (Bd)
proof_archive 4140 "7VbNbttGEL7rKeYmbk0LohQURVzXaBC7tmMnQVHZB8MlKIrSEpZIiqSiBIKBAC0C99gCveSSS4GmT1Cgxz5A+w5+kn6zu5RIWbLdAAVaoAkkr2bnb3e+2flyGcRpMKJ0EjlufEGzhE7p+ZQOaUzH9JCuv/3xkiyZYJnQ9Xc/kSPI2sev02dPyEpogwXKYowNySYt+pqsB/QRPGxQuy2wOsaqKm4J+lSJTgXNOjoQXb/54ba/nIhSvXpNPnXpwsbyewrxfUWpFw0Csg7hPBE2dbQGbyLpY1Ej/JudwPoozHKySt/wLAT75t0vg2QXGZ5QfxIZF9ufUXLxGIc0zskyzoVQyXxDJ3Xq1G2yODEkxXdJpXu0njmlq2qKJQG+TjgMPid1AYc/z7Ook3VrHvV5IrBSRySdxZ3XU6/cT8vUyOyX3bG32QEO+tWrJLiks70wyrGig3M6exz4Yc/rDoPdMX7bZPYavpf26AAnGuvSsYthVi3yJc2OKpK3kGS+Er0tKe0iSQ1Dc8GeTU2V9BF5Qik+4mAwRYij+b0ezq+JPXSMogNNpQb1NZp1erhN3Vc4ftzNvTCi63fvn9g0tUk6+LTwaV+/+4W1hlPVM/vQld6LgOQpUm0C2Kfah5Ziud+Y9rYoHgUDr9B9aoCcoRCSYhuLDSw2KJ7fmw9PIySQ0SecqZK57I4xYexIZiR9xkYUTHfdAGjLWYXb1OeFLwjdi8ws5BPF6ciNJiOhzI6B+VZj5GUZvPG2SlCwY1hZf/xWjvWSggUCnY/JmhZiwEWh1FX/oZP2hwjQwUnToB9GAd9gOiSLzzLWZxGmv1gbO2PaxI+5vFuVb0Iw35Or+sD5olTFMU1N+0tG+s09WzlSDbXj2pyuPW93WUhZMDu4VGeSBwq/CjXAyCXJI5KPKKlTjsutk8xpSH++RjPJUNsDIDj+77/SJOrHw556ElRDpVM6S3tcKMbTuZbpW7LSSG0AY41MIqxDeJJc0cjRvCiQ1Y9TP2izhlsS+3E0SD9PBzjQjitExaOXpm4aJHyRKOVYVJBjMIO4vT31XB1W3meB+Nb9q3/3W2niFonvuOVU06GrDsLVMMWQBh5LG6hRd+WGJGmqV7mDp9wIG9RVuNaQKgSbQEgZ+IulaDgr08ThTFSOGGq8GxVTagBuS5U57LtJXG6s8y3OtYILKCvbLBmGuRv2M5qGOQ6SKin0gpeen3/wIVqFmywcJTpwcS3dnnq7AO2SLeO6zfjL42QtwufIGwZu3Gc4AncqkHrYAkc9OxgBbbKySbfdMi/RA7H0BrH3smGrMHTjYxO1tNvGg2lhQ1npEcNTwPJHQGtZCieW8oL8JlH4otQrCM+VKc8plDM4F/csYC1f0KXm/3TpA+kSj9j7HMAuMxrNq5pVXtVc5lXN1bzK0sOkOkSKASMX8tjIW4vxtIpyGbNNPGZovlXsC8WyzXiXxWjnmy0I0W20DCb/DVoWDWgw52b4wSmjFVlpgCggLFfv1UrL1rK3e5Ayo9m8U1PlxFWyBqiPw5i7P5tr/tNsrvW3OFz7X8bhdE9kuns6zt4NztXWJ1riV/NpzpbIGWLMs2wxybIbMwy5N1q3cjBVaBAx4E0ODB+D426vaaaa2Vk/3DRFW/CzZm0VO1vHzdpVblYlYbX1tKYgKTc2gIJ45UZBhBTLKJGa0hukUbR0fxUC0w1yD0ywN/GDWmnQ7elBl8kYA4k5RckpL7bhtvB6XvsL"
section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]
proof_archive 3571 "vVfdahtHFL73U5y77NaSKimklCRuwcQqNrIriEtChbOs1iPN4t1ZaWdl1Q4BU0pw79pCKeQmN4WmT9Bct/fpO+hJ+p2Z2fVKiZO0lKBE2jlz5vx85ztn1sdiTPvb5O3SbTo8mwqfhr1YFXii3SMa3hNRfByOErEz47WXaOgtv/uZlk9/4l+fvP6K5BkkOjKiZzWllE5ITWhidSEY1E4N8mwK0bY95eOHJXR7i5aXF+QVC0gQFAxAqxBuxYukTQmW/c4nWPx9wSdvdbr3W4NC0onf2CCapyJUnB47qoyM54oWtPXZ6rYxw1v5a1vGIf31C32Ztq3OeU3nUHZoFw7NxquXvBOPaUDefcSnCXgsCFkgdBMwAs1x/tVLnwopFD1sU5/Sa3RIJFoQnC6//5W2N3Agy0VKugjzIshO6PEDmpGiPdqxAKsuqZuUZBQpimifGHkD9RPypOICHHzBmkYPUMhdiyeXvBWF+TEy2aIZ7yjsKCz2UIcX7mmTOrwF+7fZySa74cgUS7nuEdQm1LRqUddI7lLXp8df3VjlznW/T1A2wuF9qO/zWXpED5zFNNSGgeCFJtnA1yZJE8DMHr/8kWJ8X1Ieqokg1SC4jViZ5dDbRyTrLH5Cj9dYDMk6ixm/vvMdNqhtrPUp5DyZutvHbUAH030ueAqsFGriaO9xFD5cr/O+THbgLJ83wJtzs62QMyBulhCnMbOOi/Fb9XzXaaFpjCG0cj0G5x1M9MY4wVSJVhji5Ql5M1tVJq9k7lpZE4tKnjl516wiXk1P7sGgsqmVB5qEUKTvl33+MTyrSdnYj+D/I1PPHVbZotEZotaioN411IAOO9Q2sPXqRvXyenW8Nin2aRFjDMgeXMjwVJDowMkHhmEL+R8OqOPa7dFwdkQ9H+RpV+ljRqlxlhyb0KIsSYxMx+mUMpWc0XCc5ZEIxKxB5qmLxyOjky9ouHz6g5sFrFCMgjyxm1GmJjl1rKKAbYHAAyvNx0kJq+YcPg8qezULBjSpuWu1azHEfBAWraQI9DyKgng8biFMqd/qBTWQNS/WrGSzZec24eAa03IdDVbS89EKCKqQiJoCfLzRGWWpmIR+g94txoDCDJHZgsq6eTYaLLh4mspz1pn4JowK0nqe8ujlKegh4GwcJMJ8F25CGT5WLkGFfR/nMWTzbHXIl9xUfKsdiK8FFLhfcPU9f4Fx3ZpmuqXEjeXz30tVA5Ut+USYCwrrXd9yDMa9WsN4PfNk28+M9EkrhJJ7HPFj1R43oVfvVoDRKfu4CeMMCDrG8LbiHpuJju7QdK5lEIW6uEN5rCYbtjBytwG7DTocBOamDNynltkRhUDU6YtOg9jqcXwa4L9d6AYBXhaBFMtvLwyyOB0X8WlcnPlWy1zFQTpPgjyeyILr5QjpdjKVUXXvGy6atEecEAb44s2FedhWbjLb67gc/G+/s93Yciv447hUppTAVTAOP0XlKizw8Vtd8h52AoVm6dfEGyvMlz1OqgL6KkGgU2AgapAPbrDiH9DROrR4kBfZF6rXJ+jr70De//cSxBfVu1+D9phaq+P7X7wa+Sgn3jq5jb12yV4ukrlpaJUtvq39n39UFLb8QE8f1cfYGmvytTn53gfP/+tBC2F9aKqSiusVtJT8MGiX3I7BUMQHcPU0iQv0pr5j56OmIXdN2S/gI24Cm2ml6u5mO91Ri2xUhIidhx5GgOxi3pm+HPCwsFpvoLudumIGlPjPDswdSPAPyDJYXirSwKCEqyR3DHlfiJorLxQ+3rSA1NVI911M9kbw4nEAjtVnfkufpWmZnrs3cG24IaDUFQdZjI5d4QLLXCIWbBmv8ajKzQxQGdfup9Eb3oWuItv4Bw=="
end
end PWE
end
