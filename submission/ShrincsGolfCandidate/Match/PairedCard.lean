import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.PairedGrossInvoice
import ShrincsGolfCandidate.Match.PairedGrossShelf
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Allocate the pair charge between two square roots by integer inequalities.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (one two)
proof_archive 1650 "tVS5jtswEO39FVOSKoStFzHSeV0luyl3sSAomaSE1RWdFpJ0QZC0AfIHKfIH6fMp/pIMLx12DqSIAMskZ+bNm+EbHYSEiGe8iAWQATro4RpO779QuN7CLj2KQ1iXZQvEruO6rNCFDEFH6aZNRFmL3AOw5vUZBklwdQXPoEe8DeCDgXD69BX6gPi0NiKA1V7nxwCfVqQZy7sMEmA0bGteNEBe8DbEM5YJZv9kC8xHaNKaD7ukeYA3NuURRkv0HRDuiHZIOppIG8qmiDVZXcERPdXK0oOtbZyKtY7BqJsZjXiW8F7Ard6SRdMsaPS3ytbH2IuEUo95d4mp6fB/xFSgZsxXWN0QDAHpArwPXQrBWmjg3ubUFwYQ8yw2C0DcrZVIgG/vBHVaqMnBoPUa6kgNFhkR1LieUbqFuwUsW4MZnvc+CiNKyRZV1qlKWqxjKrMqG+DYaQyNRhaXBXYH9rgTRx63cB8WKBvVzgGNyCTLWubXQHCDSYyfgP1CXrxpUlVYeUns5CyvWUZaVhJOHz6bldIrV9w0hHlaLEWM7sFyEBWFga4d1ltFnTxt1qf/lFVdkFhJXwbKi9/qBU4fv/1uIHbrj42Wr/S2m0ubcrfHG6Fv09WHhz++z+d+iK3k0OIlvZ2/A+aWURJeNXppJUO4nRsUEuwodd2CP0VEc8QNNZ8+LTR9AU5w+qktOey2lmgqZZhXSGpI2wSqt5XzQrZ6PqestZBpIS6GdYeJ3Hg/Z7PzAA/ayf/iMs8fJ6vV+RlQBT6zNb+sw7So3aHp2x67qXD8rtz4lblQ3JibFCt42D9uFp7yF56T308="
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Take the worst paired charge over all possible partner orders.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (one two)
proof_archive 1470 "nVTLbtNAFN3nK84Om5Yo7FDVgFSpLBHLSlFljZ07thV7HM3YiVvEDiGxRWLdDQv4Avb9FH8Jd8ae4ERq07LK5D7OvefMGS9JYi10rUgbBBpnuKiqIkSg+Nh9+cEnyaePmmTeovv63Qb9b4iz+QQoRZuXTck9J69DyEZBYP6WE6NUUqklNAJhS4aqlqsg0d39Eqdtd/ebAV6JcFJnVGkqd2tFKY03+7Ta7fMZwfYpa7pVgowLVlOZa1Oj+/aTzya/Je4kTmjMIUVhyDX5sjlmzNG1S6ywdX07uZhOj3GyZUKsBeIbri2oRspM/WYcf6YMHtWqAVhOihg2qrVQBu8iBAOglYZHxTeoSkqFI2hbcQ6PwYMsSCY2hKuRAufwuwyVdqEdByARhpiiO9//gcnLNRYELYtrF6NWJDU+iHpa1JFpkiSqZFQQMj/sckTcXeE+137qIeHhTkJcMYydKbBIr9GYXKW4nCzZrSYTmg6s2mDzdB+kx/ycSyh79WAnKsw4QtYYHN44A7xxCQc28oJyl2lNMni/d4KwMrzPW1pOdVXVaEa5+CAXOJOFQ0UsCqESplrmih3zMg7t7rYgZNTYr7WH7d+OE+nIw/knWq+LxGPK/O/z6bHXXDMbuZLbTCmKgsODpv6dPazZMcWO6OXG9ObZe7hWBkd9sL7eYuHKTnMZKUqxnip6Yf+sKwO3tX0Bvf/H36iIr96ZvMCt98Cz2XDvY2xs2rEJkYEmfwE="
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Allocate both directed common-low charges and verify their large-count fallback.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (one two)
def divide (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2) (L J : Menu)
    (n : ℕ) (k : Prefix) (z u : ℕ) :=
  share r n (L.full k z u) (k.size+z+u)
    (fun l w => J.full l w (k.size+z+(u-n)))
    (fun l w => nearRow q r G i j k l z w (u-n))
def revDivide (q : ℕ) (r : Bool) (G : Group) (i j : Fin 2) (L J : Menu)
    (n : ℕ) (l : Prefix) (w u : ℕ) :=
  share r n (J.full l w u) (l.size+w+u)
    (fun k z => L.full k z (l.size+w+(u-n)))
    (fun k z => nearRow q r G i j k l z w (u-n))
variable {q : ℕ} {r : Bool} {G : Group} {i j : Fin 2} {O L J : Menu}
proof_archive 978 "fVLBjtMwEL33K94NR62iFSdUgVArtJUQsNzRKnKSSeNdx24dZ9vtiQNCyxWJ816QgN/KlzBJ07RbSg9RZsbvvRm/cUoZPkrnS4glxqi//AggHEdTazWHMw5nzlYLjhVuOLtUBs85u8I7vOX8PZkqwPjVAKgfPuMWGhuskIwgtbYrSrGE4/IGQoel2tBwNUwC1F+/PwFo5ojbLWDTAVgSSNWdSqnFzNCM0LTtpYITyt9+4irUlPkw0bak8+CHX20XR3dvTjbajRScmLBt5NQ87zv9Hz3wOVlHxdbtUEs3Z3zOBm7t37dtjWWDGyf51FGm1py2pnYrakcWkrNzHjMpPoIcT9UpLRh2gZfYjy+qrrT3TqRcenGAGh4aOW6VyirLVKLI+Na9/jFAGGKfYuv4en21eTaI75lpYy/5XdWPvyejaf34pznID+gSMaPcCp+2z2FU5tLRSGWRoTmq0NCzXSLie9iC5jK4hvSYdLx+wU+pizPUKVMrk1mdHtyrkeONGF7eB+nDotKRpoh/EJdqTWnorPVRuUQU/FsJQu+kKfE66qZq6LsvsUVxzXVay8TjWPwon2AanCwO/gI="
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify each small active pair by the two partner maxima.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (one two)
variable {q : ℕ} {r : Bool} {G : Group} {i j : Fin 2} {O L J : Menu}
proof_archive 1519 "jVTBbtpAEL3zFXP0JshKc6pQqRRUURSRUFUKBFWRtbbXeMvam67XkHDKqWqv/YFcemi/oPd+Cl/S2bUx6xApBQntzryZeW9mlpglMJU8Bk9BDwZSCgLeBR4vWF4S6PU7ANtvD7CEDURdWPoJV4WG7fefeC74hsH26w8T3IeEiqK67lB9OCHGgDmghh9vjNWiLvykFKLKbIwdnTKpWAYfqNKFH6UsWjIkliIba4IvoOA9cPgMExjDOTJl6LP0FYzxmuyv6O3ZupeMqo+lYAfhKA7Ce8TwXCuJPAQyWSMXCiFaw/sgogWG3WLSE3jTCEDf3z97d1m7ReVe26IuIEbAayf+eIc8jizWotkdjTRMlM9zgZJ9QdWCtTkhkRJiUsfIUFOew/bx11l3sH38bdSkByLMR63hU8xXPGbdS6p9GsdBUYZILo+YCARL9A1QDWcOXLHVu5cjBnWEYBqGpv54P1FvL5I4sJGBnVcwgTy9pikt2JWBDfkdi30lJWZ3fNMnvpHjmxlfbgYu1864m67U0JSuGFzjWEIqjCbwMmyld3U0JTAjWH1qF3ziG6l+JCTudSOIHOirXsmORaAVzQvwipQqFuAQFVYeQoDbWeagIYP+210LzM1tAWnyQAv+nCSNLDLA6qF/6r+yv6e4IF54DzJjC0pIM1Krd36gd3p0ZfVOUXGlV/FF2gje8SIHk3pR8AYH3RY8dgQ7rft/wRpZZGaGBKgVTK3g25bggbPDWSmCSGaZkWfXdV47q6dGi4IvcvP/sjZLM6v+PXCz8LAwhxGpGAX4RUbX7eu8Ym4WpLOrWJRJwiPOct1NLC5ozWZPtGu4bZiSN509IfPSjA3fFwSdJvWTxKxO7PbASWwTYHaT+Lm0/wA="
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Supply increasing distant prices and a zero empty-head condition.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (one two)
proof_archive 1372 "jVRNb9QwEL33V7xjIqKqcFzYIq1U9oJQ1WtVWW7WSdxN7KzjsNsviQNCcEXi3EsP8Au481P2lzD+2K8uIHKJPeN5M+/N2LYS2ogGDV/Ipm9Yo5XGbQOFAZYfv90jKcIKy09f3T9FUpGlwfLLI1SKwQHoi+FkLrxjtVe0HwxxeU2npJr0uZVakXUubUWmO9wIozE89iAVfy9w4sGHOApx0I0ouXebOc5PLnxU1+c5ochqFWpy3okO77g9FDOmDast0wWrBSqfC+JO+IO/fnocceF3YsFzi4RwEhdaCx9kmccXaXpoDVcdEnIQI2ZkWVkwsPTAbnQjV4vbtWC3Bcpdye6DZMvPHyAzEkR6iUrIp+qpPfXK/1Iv8qAqTVHvCRS9rtLAw5VDnZPVwUQUMLKTqjzlxoZen3Er0vh32YteYYob5EHrVW3JzbPnqXdyl2Ntzp2ZgKbgG5UoB3VnBz6kRdIamQtoJZBsVVKk6RZzSyynuEJN0jWorlA5lkYUksLeyIWYHPq5ZXjNNg4iG9u3M9zJfs31Vs2p74gfByeik8yLWV1RSR5+I6dr/B7cKotH+xNQnT4RhpViW5tkSstTR2JBGyf8IFy8MCxF7IYblG3FonkwpFNrxgGZPLGSONusE3VBYxwHPFDeiflnX/8CtmalNJtII9zVmq2KTwytRlrXtBx5rmpKfXsrLw031zBkHpN5bHTfxh5IavmA+qvwIg0CxfjFU0063ogzPccMBiOM4SLpKj18P8oWy4cf9JjkmyeFIsJrYfDq5TE62bQ4jwhZy5WoM6str7OcyGRdb9q67zI7pznNAq0szJwf3UnmKwiW3Oj2wqO6i/gb"
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Define one simultaneous update of all directed prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
variable (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
  (D : Gradient) (U : Sides) (i j : Fin 2)
def placeholder : Column := ⟨fun _ _ _ => 0, fun _ _ _ _ => 0⟩
def seed : Menu := ⟨sameRow q r B G i j false,sameRow q r B G i j true,
  fun _ _ _ _ => 0,placeholder,placeholder⟩
def takeTwo (f : Fin 2 → ℕ) := max (f 0) (f 1)
theorem takeTwo_ge (f : Fin 2 → ℕ) (t : Fin 2) : f t ≤ takeTwo f := by
  fin_cases t
  · exact le_max_left _ _
  · exact le_max_right _ _
def update : Menu :=
  let localBook := fun s => seed q r B G s s
  { seed q r B G i j with
    group := sharedRow q r B G i j (localBook i) (localBook j)
    left := ⟨risingPart (distantRow q r D U.left i),fun n k z c =>
      takeTwo fun t => divide q r G i t (localBook i) (localBook t) n k z c⟩
    right := ⟨risingPart (distantRow q r D U.right j),fun n k z c =>
      takeTwo fun s => revDivide q r G s j (localBook s) (localBook j) n k z c⟩ }
theorem update_smooth : Smooth (update q r B G D U i j) :=
  ⟨rises _,rises _⟩
theorem update_void : Void r (update q r B G D U i j) := by
  rintro ⟨a,x⟩ z c _ _ h
  change a+z = 0 at h
  obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
  exact no_direct q r B G i j false x c
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify integer updates for either direction and either target order.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
variable (q : ℕ) (r : Bool) (B : Ranked.Library r) (G : Group)
  (D : Gradient) (U : Sides) (i j : Fin 2)
theorem update_parts :
    Parts q r G i j (update q r B G D U i j)
      (update q r B G D U i i) (update q r B G D U j j) := by
  intro k l z w c _ _
  let localBook := fun s => seed q r B G s s
  exact ⟨takeTwo_ge (fun t => divide q r G i t (localBook i) (localBook t)
      (l.size+w) k z (l.size+w+c)) j,
    takeTwo_ge (fun s => revDivide q r G s j (localBook s) (localBook j)
      (k.size+z) l w (k.size+z+c)) i⟩
theorem update_rules (H : Directions q D G U) :
    Rules q r B G i j (update q r B G D U i j)
      (update q r B G D U i i) (update q r B G D U j j) where
  same := by
    intro k z c _ f
    cases f <;> exact le_rfl
  group := fun _ _ _ _ _ _ => le_rfl
  near := (update_parts q r B G D U i j).checked (update_void q r B G D U i i)
    (update_void q r B G D U j j)
  far := ⟨D,U,H,fun _ _ _ _ => rises_ge _ _ _ _,fun _ _ _ _ => rises_ge _ _ _ _⟩
def measures (D : Gradient) (G : Group) : Sides :=
  ⟨fun i => prepare D (G i 0).left,fun j => prepare D (G 0 j).right⟩
theorem update_dir (E : Gradient) :
    Directions q E (update q r B G D U) (measures E (update q r B G D U)) :=
  ⟨fun _ _ => prepare_ok q E _ (rises _),fun _ _ => prepare_ok q E _ (rises _)⟩
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Launch integer iteration at the terminal price and pair the two orders.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 720000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (one two end1 end2)
proof_archive 654 "fVK9bsIwEN55im8EGkXQESldEN2qDt2oUBTIhVhxbOQ4tPRlWNvX4kl6tklK1aiyLNl338+dfTkV2NJeKCXUHgs8kWqxSEaAJIvM1BxbatnWiqO4nD+LVqFCyit5AKl8jipuxAdFcJl0MHc5f7HgAPm+IwfuNTGLGA0EsBzQwzTcZCBzlW47F1uSNlSjsZmxaVNrbUvu4CUcbhpNfgpKfy12kpSaQkb/5P5a6aIgw069RRwiiW/FY559YOxkhZN6FO+Ux8dMwr5pjP1ziMlkEKEVecTcI/gnticWLrMjYcWuAcigaX9C4mU9FDntRE64q8gokh1z3TO7ImbMml05jagPeO3zG2a1qtAyv3lGNy3XRm9aDPMSu+FpysxQvtSNxcGIHbGI19VKnjrxupURVhHWm9E3"
variable (q : ℕ) (B : (r : Bool) → Ranked.Library r) (D : Gradient) (A : Menu)
proof_archive 505 "fZBBTsMwEEX3OcVf2hKKCstIQWpVqSs2cIDIqic4tLFdJwZu0y1cqydhHBdUQoUiK2PNnzffX1MLpzUqbIKLHlVdANFrNRIOGEMkiNX0lxBttGj4q++xlFhD9KSGGGhI9a+mLDSD6ZUskx/Ixhm4VfthIk8Fo5OHA1YM+ku+7EkssChGQy5QD6+60IS4Z50wvOmpd240CVHh0UWb55YzvJh8/VzfDAVic8/OcQ41DNdJ3+ElXbPnZsjocybpoWs+rGH11tB2R/OJ7OvqAHA6flwE5gN5FahxO9YnmSlvb/7v352On0yy9D5e2Znz/V7KkUGcFboLKEtZfAE="
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. A common six-block witness covers every opening suffix.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable
structure MiddleCert (q : ℕ) (Z : Offer) where
  d : ℕ → ℚ
  x : ℕ → ℚ
  rows : ℕ → Offer
  back : ℕ → Quotes
  begins : Begins q d x
  initial : rows 0 = startOffer d x
  layers : ∀ i < 6, Layer q (rows i) (back i) (rows (i+1))
  final : rows 6 = Z
variable {q : ℕ} {Z : Offer}
proof_archive 1288 "rZPBbtNAEIbveYr/aPdgFZA4BIVDI3pDqir1EoSqsT22V9nsprsbQoW4oUrcEBJvwJPlSRjvOqUIJ6io8SW78/878/1rh46t4xXeqrrWPGcXisqu1poDI5tj+qCAGyxyZFeyufvyI8d0Avn5QKZWppXqVb8Q3QLTGcpbKXf0gfEG2aV4zpXBKXZ33wf3n85L6VY4u/U4ze/tgNvi3bxQRgVF+n3c4o9UBcyLkltlfLF2quL+gElS7+6+SbFRJumTWlpVS64xtBCzrGWwl8PEWbMxUJi9lr7YmMbqOlVewa64pVwsmm7Z+Un4O7BaUWul378CyzyC/D+zVucRJaNeT27pcdOXacWyceHsep/ulvSyz1WM+1lJnqjcff2JynqZflGUNnRxN0dwG05A1z2QxCldZnKaBHx/tfHIPNmu+2eMq3V2s3401CdC+RvrM7JOVo41BWUNnsk05VG6EuekfcLzHTmuL+IVL4Z5xvjKg4TJExHRjUEaJvfEjM8fwxhFgN0aL4iaG/kAtZXaOOfJXulU2x2WlkcuPRIfSaR58kBe/Ecg8c0eAuknGovjZK9KYYzLDr8bzYMcfgE="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify six paired layers by exact iteration from terminal prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 720000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
variable (q : ℕ) (B : (r : Bool) → Ranked.Library r)
proof_archive 830 "fZLPTsMwDMbvfQofWyFVjAOHSeMAEpw4ILRzlTbuZtE5I033R+KIeAAknoU7j7InwWnSsUrAqalj/74vtjXWsLBKE7KDlGEKh9ePTD53Q3A6A6qBYQbn4JbIx5u8Y3KATYs/oZUiTrQwW7SEbcDB4e0d7pG7BOBFKLMrKHFBzMSLPsRnEx/EjdCf4RrSoyPOII0ozhKRNxZXEV60K2PccuT6MYZijYcJQp5Q7kWpUq0HyenrE3CnKgetU9ZF0mm8W2vlcJDI8/5RlVhCKzL+MZ56InMZM6yjeu9TSOsGb+RfrtNYKYlZbupajtslWhRF7Tl1x0C+Bbe0Q51vVBNPbmsgDUdkfQGUScnu3xLDeFIyCSXWbNuhin3VuEPBk+SVqnoa5Tnz0BknianR+u/hBIxX6ifbawUPpelYS4JckewLiU/fuL7tg2qj9mhlMFD4u3StyBa2ayJ3JFgMksNoonLeM4RVEwcJWzfHhQljIdSQzn+WRUywlh0Uxjw4+m1Q3tEw1j5cmdW6QYcwT74B"
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Monotone directed rounding for weighted integer sums.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable
namespace Fixed
variable {d n m k : ℕ}
proof_archive 1462 "pVRRjtMwEP3vKebTSUthf1d0ucFeYFUsEzuJlcQOjkPpAhIfCMEvEjfgZD0JM3aSJi1IaJEijT0zmXnvzSS+VNapBpSxfVECK+EWXsBLkAkwhWcDp++/QKZVgpfM2Rbk4KvgdgdvjiuArBSmUMDMmslnN0nyXMYEDDmVa6PgXvhtrbjNee1512cZMEY+qd+RR+ch0PQ1lMm2aR284gm9fYAHSqM3KLqhC1qe2aZBAHKPSbZRhVj5kcd7kXkegC64GDyfvvycsWAyNQnskM3II7w7YhXG6+6IbdggTQnodXmNxc50CAyeosk9sEzpOhIBniCbCRh15Y01NuKKGjZXqg6XhkBNCilOxumi9LG5kJK8ZKKXui1b1epvw6zS67ZVOm8c1BBtWx/HvSjPs1Rb74TpcESzCY0CxMlIqPYLPS9lqi6EmqA7W9e8ywShN7RicWgfcijiGU5ff5D9FNmdvn0GvYEc9ECjAI3ksDmEWkgvHyLDtZgIEvbQT73djJYQdn1zRo8XQo4G8t5gGw67O8SsJ8i9MyNiAZTxf6ixHAgMmSkYPUXwjNi1kX3mtTXESBnlRK0ftcE6cNCepvURHpWzBDYSQZmDN3x9WKrEUGg4fL0inXdez3Awvb5JBixMLOCMacWYlkTlUVlSEvcTqs1yNyoQ+5B03o7zNsftvtwWjrVpS5LBLqTPrOn8lfRzLRkNLowNf2KUtcN0xPrapNWTBO1008IDFt//k6JX/dd/BhZ13oU5RQ11ucGntYfwz4yyOQS1+g0="
end Fixed
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Expand the anonymous arrival law and reindex the triangular front sums.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Fixed
proof_archive 1380 "jVPLjptAELz7K/oIC7bi60pO/mAPuVoOGkPjmYWZITxi7yrHaLXHJFJ+0F+S7gazZmMrRghBP6qLmuoMc0g95jkEFhwUcA/HH39CuF+BW6Ta+wYpeAf2S+DmRThrNfoaLXS1S/BQKZf1jYdTY5D3b3B8+T1AzYAuagALuZSu4Pj6Cww9X6FWbocQuGgZxgMTxjM0kzgdIiNctk8EYlzWpa3xjvI7dFir0jwbtyPEvWk1VXyHZ6w9rD5CY2wFaxoaC+ZGkk2XpoytqUJIpVqm27tzdtEZVyKwDIlvIuX1HtZGx3TbrkyazsbHl5+EahOVZUlmmrY2242UynzvyidYCwHpUE3j080I9Vm5ArPF1rikabEaEpgbhwKaereroc5LyDtWRBv+s089F62+IWjWxqJNRMUFjdRmhG+03wPpOjcrNzfRkkQEb3Gn4jETUDjk7FtO2ok/lxyivoBEiM5KKr9PWMqBMJ3AxBZyBGKKmy3x4XZLmNEOZxK/uTHm6Xwcm5ETHQoBlox4jdF7ZsEVMhx+fBeeG0owr0cyyqAe1xWX2yeohYS5OSjmV5x+0dqX7Syn3g1ukCOKp5/04x0vOaH8j0t4cgJbnBwPl5DEkNLSCxH+Y/4H1S64npq20pjgV36P+wTFsMzlg1eIA6lyKZZJiXk7mnEc7R3KznHx2Tb1m7IcRbi6lqqqiNVkuSRuXEvimtP6yHLdsFr9cvFzsl4TpTazvw=="
end Fixed
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Dominate every priced triangular row by its anonymous arrival law.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable
namespace Fixed
variable {n d : ℕ} {u : ℕ → ℕ} {w : ℕ → ℕ}
proof_archive 1760 "tVTBbtNAEL3nK+a4dkPU5gKqKD1w6YlzJNRYjj2uN7F3zXrdEBASB1SFGyD1D/iyfAkzu3Zctw1qhUgOm5nMvpl5b3ZsjtpgCUY3Ko0WRqZXCCKHUziG15AGI6CPuCB7t/0KEnbff4Maw6u5CtetmUIIicYsg5egyBdCAzKAU3c1MbqiCLHb/uTw7RZMrDiFOjoJxrDmSAZxcYJgAxCNUQTVENgxwZzBYkNQcVUVG0Clm6sccnIYzKRCeBfbSYGRzqKyKSL65Y/MwnkEos712nVCyIQDla6lldfSbrgzs4b3XXiU6LKECNLLHpvQLJVbOyhOdD8FuROUBTtADOEhCroU1E/0CY0e8726KbuTM+HHOLFABuPSAVnDHOYSzt4w79In9h0WlkKSBESJZeR4nJQVxQZBMHGFRvjBC8YZ4rrWCZVI32BkO50xNp3MnzOW9dst7G5+8fnlL2Jnndiowjtis1pDkO4cDgAqEEYXhde9bZI6JNiQpoWFZvTMIL6N6xysaZDwm738zCMDUId3BBpOLQmQYiJT7KYXla/vrE/YJjuPCEQqa7Qju02wu/kBe+Z6de4pb+RV7qS/cHd7bjOjlT1E7kGSl2OQR0vPtQtiuqdzQc7A0b58hHj/r7dPvEVieOh/EmTveyG9d9nKBEsSqkvEFTkw6CXL4qIealZLmk6t6NkOpCOirZE0vQU+S8p9d3fk9GtjOpft2jjhADJY5IHKK8hXz14a0/nqaUtDMJ8hvbP/uDwGw/nYKmnzHtgljos8vkaYMYNcUJymFLZwmwWftmc6jIox3HZa8aCIWbt/CCdfdaXPLiG2UHWWq9URRoKtgv59PdhWk3pTllSLB/W6iwOvsOpX30OgYPQH"
end Fixed
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check upper rows against anonymous arrivals above eight active labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 8800000
attribute [local instance 10] Classical.propDecidable
namespace Fixed
open Pair54.Flow (force)
proof_archive 782 "hVJLTsMwEN3nFG9VOZtIRUVApbJkVSHEFlHkxLbiNrHBbUi65wpckJMwttNf1KpZxX6fmTceIRWE4+0arIbBClP8/fymmM7wzDdZ3VRgL1y720n2VNk2K0pr19IzUzDP+LQt6vi7bvIApIkg16KUxWrOWzAJdbBNAF5VmEA1BiVmj1DWFTI6cCHwgDINoCGQ2JG/hw3GEeYDbazOI5jvtAA7kfOdvDsj5+giuD3IL5XXxxSEYeVV7xWmdr8wNCInuYMfQEemOTQNB8ffni+kAYsvcUdViJhiNDqb4aSHQ3s+wSlHR9ryuNXBtDWWkbS6lmcQ7GZBDw2mnDWbEJD7eOR2KeClpMEmHsfUhQ+ebEppnazjZn7Ir+Fy9isbL2corFSqP9Hi5ltqoTHKVqInBgJduhZvc/0ts1cudNcvM/m/e0xVyT8="
set_option maxRecDepth 8192
proof_archive 566 "jZFNDoIwFIT3nGKWGDcuAX8SuvYOptRXISAkpQaNunPhBbyDN3DvUTyJT4w/iAuavGQ60y/TtDamwtASZZIvMgoRQMWk0qms4GGAMaxZEYIxog3mpJI5oZ+SySlzbAMV36jfEY0KG4c/pV53UjRJvzMpfm7bjcxkNStSbAma8dvhtIcrWRHTHm7Hc638HtyIXc16ULv6netnHjjg9e6n2v/0c2qULKmERJXYGEZnOx6MhpNXEjWSxzB1vYDWUtnXb35bz6duOaKNib+HPlshnDs="
end Fixed
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify uniform high-occupancy replacement in both directions.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 580000
attribute [local instance 10] Classical.propDecidable
namespace Fixed
variable {e f x a b : ℕ}
proof_archive 1070 "jVO9btswEN79FDdKsC3UQQc7iJd2C4oOXTwEgnCSSJOuJKqkfuy9KNq1QN+gQDt0755H8ZPkSFP+aWKgXnx3vPt+jmIjmNKsBM3yNmM5BBpu4Y1SRQiBYBQzWMIc9l9/u2hhy5zKnJJXrsyPDdw1jIB+gdhS0xb2334C2pmS0jncAY5TSlvK9p9/wP7L9/P/EG7ddK2l1aKJkhMIQgqtg+KasbdoBB0FDomAlpDuaEr38HCYm0ieVGwNQboDVbI1EtnjnwC94l+EdgfzMIxpKt0lGRpmQFATITqW2Q2dPP51kIRVKzqOnTCBHYPecmJRJI1uGQQF9on6CLQswcmaEaq3SNMFsbyGQcNhLUaWNaiq2MHDO9mx6APmchtxpTOWsE+T99hEmOdDaNp0CMu2sKEDIRjLsRgHjiZcWt0DTwzYQH8S212I7Qd9h5sYz67rO/rA5Ql9Yr+MCCsr0SE6us7NHvaoXUzLO4NyQxwLw4Yxe0WuEHtHWNfUybWqmiTVMl8zfyCrRiuQsAEhN77mjN1fGOuiG29NXrHmx1aXl1e51LZPZQj3vhM81mbAmspnaNYfeoO5xt4MV5UW1mYMrZHVGlb/7pWcu8WNTrY1Q33uevAs5OiK7i6aQWDJiiYxbZYliicFfYDb0zX+h7Yj3OpFMBn6Z+XfE72BJw=="
end Fixed
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Scale the single-row linear envelope over independent target owners.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Fixed
variable {u v : ℕ → ℕ → ℕ}
proof_archive 839 "jVJLTsMwEN33FG+ZQFUVVqjQIoHYcoEKLCeZEFPng/OBFCGxYAEH4AZIHIE9R+lJGMctBAESWdjj55n3nidTJZQbSlGGUpMI87KCZzDBUZ5rHx4hxg0kAiwYXD08M5bY6PEeCpdD1HbD6ukFi63Gxj4mA/BXGBVSBIMvinqd98tVg8kUQcuViWwIJ7gtkCF1mnfWx4TPrjxlCRRbm6NXdMi6HDDXmKe1Fpriih+Upmy9OOuu6EaGFU5lNXIJYpMHARq4Umdu6DZbFrQilCWVWLKsxBRjfv0rez7AHl+/v6FUaYH50iZ3YZ7pFnMVi4wusPzGoS3HdtBZ39ntlX/WFDlnObuGYpURQpMX7BJe0CKiUEW2GWOWjyjzcSi6XEdvcLA/6xPa3ziKpS5J0JWoTE1D1ugAG1jAabEP1x2Tay26aeCmCMR1xut09id+YgeCEf9/NP30n83Sw9gQHcsysa5+eT93R1WqUVXLg1ibrCexkVFW5rATWDdl0PP1SbawI7NglsgGu+fK/48Am1e+3ydkAOPBBw=="
end Fixed
namespace Invoice
proof_archive 674 "bVKxbsIwEN35ijfGKGLoiEQHBtZ2r1AUgqOYOHHq2BCoKnWoULtVlfoH/bJ8Sc8GIYdiL+fz3bv3nm0KrjSv8GyV4UmbpZIj0phirpRkiFoKF6LGHcUdUhxQUqZ//2Ej0Hqx2NL5UfNcdOiP3+7qFVHhij7esIlhsUH/+YtyvMWGYer7/LiHmkOjxQnXnqtuXNGIGbUtRMfXE88xyVRrkAx2lNvaB7N7FEjYyAy0NVqtbWau1JlAXwl50ULHA3aoQrHRLbEDRXNlCs/bwIE5BM+qIULEqhoTREM+FIw5tb4RLj0QXU5yoUleOWnFgXtrxqFjBvJcIU8VO2yJxgyrPSHqHZ4qKxPJc0M2VRWqGC7h4+Gkk3GWLakvbRq5D/8B5URttEIToKZtq7L4BlzwEizuj1+4VDtw3qVkffjJ/r2ccA6t9sNJSzb6Aw=="
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Terminal majorants and the constant corridor before the first turn.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (end1 end2)
proof_archive 1731 "nVS9ctswDN7zFBilVKeLN1+v7pRrl7ZDM+ZaHi1BEmOJtEkqdnId+wqds7avlScpQP1YStz2mkUSgY/AB+CDfIXGYgPyFq0sUWRGOw9RBhpew+P3HzG9et8SMoiKVoOA1VvQMawYtIL13RmA3cP1gEvgnTpgnrZWd/G+EAAPMvO9I3yLzJotRK4ye7iAN7D8mlEo2BqnvLpV/i4GfeZ7eluUm5Pc2PGc18XIy6lmC0bXd3DN0OST9Klr18JhXYTDPVojmrZmjkrnbeaV0RRxr3xFpm/AAA5sizqcXZtl5FcVGckAkFVSlwiNPEDU1ddVlr1axHARMy0QAVlRh6Ai1s9hA2mmhDsRWJlC1Bg+w20YwqM2bVlBRN0yDZYyhmispEYQcRzwXcdPB4SI6DK4Sumh+BmPzS6UdTQeY63KjYVIwpoKzsemd1UP7jWWSmulSxhwq54uz2QDNTdveR6hzhewSZ26RziHcKrDKR6HRRfw4PkOHVpdmDqf5CmhUYdjuvlwZ/pNjnLhsVpG51jQfElasv4sPTqqpn8z3ceHnx1b0aloQjaBmacbgTWGlHiipO4UPz78mma8UnnI2L9XQ74QccoqOWnlaMNwWrILiyRUhEhNV+G9lblC7VOGpD2EEdM9DS27HqEdKpldTY7qPC4uyyhXt8JoEticzNoYXsu/cOkQ/6ASQC9m0rdLNPKGJbubi/UjW6X2DnZzakc50QYUfq6QfYUWWZbSMmnnpfXCNTT6Kl2QvVZEYaiG/x6eFmtDdeZwAxgE0+19V+muNR4/0J1kTJrMZTtTwmTQXLzbtdL+d7qrcOsFCZ/2NVcWw6/RPWvu5dH1tLv9bzkIeuQQP9mKyf6Jmfb7Ye6SP7t4M34D"
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The terminal far price pays the whole common-low charge.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (end1 end2)
proof_archive 1807 "nVQ7btwwEO33FK8U5YUApwgMA04qO64SwylSGAbBlagVbYpcidSu7SBdmhwgN8jJfJIMKe3XG3gdqJBmNHyP8+ZTyBKlMkJfCy+RKJziQhm8Y0ju6fuqlaV6IOOJjOefvxlOz0ZA01kvvxgJ33YSCvdZqVrn6e3Uk8QTys5A4+wDpCmOoaN7VBCXMsoroS9Ei6RZYm7SRvxWOWWmV6L1SArlvDD+2i7Q9HyfWlEoaXzWEdgS8asqpMu0LMnDRr6StpU1XMO1xPcapuf6gaSirzqt8fzrD0xqWDB7g7gxeST6ySPPrfGtwCVZ8kHkHlVmrOdTutBn4bO609xJXXLt+fIbCRm25DFO4pKtrxEV5q7pRCv/kfeu3PlKcLoCcIIUybpQJDmpnGLHw0IiMR6bSjdDfE4n9rqXiVdiLnEeTKqAdCGN/9K/hyVAMZvpR2jJSUzjwNfqkY9eRHbOKM6pegZrKPZmzTeGcHQLN4YqeWAeb5GN4XKhRTuGsW19SyidKa0uUNu5LOBtl1f0nmmhzDbFgBJ0I5SQBZ9Y6zwRzmUrpjKU3/nbvQlcqAdZZK2lKrsGPNxeS4/5dgVJwnUgkjgGw3Sk2LDYUvXQlrv1DV356qjNV9WjuSFyCl1dN4mnedBpBcDjc4ykCwf3DSobOiiJ0HNqxxB1F6I+ckamNX3xOKOC98QL3Aze2+joh6Yfv32SxZy/BfydhqhQ0e+8Eoaa761df4BY6SFBRxHt/YHsR3g1iPBsLadiZyMUtpvonY1wt7UT9PZWWNCwFm/cDHcEsnjrZoiHAtXQW/0cxHqG8gidRzCOMyQn6QEqMaQDfWytrTM92cs7s56elpGZDnRhJHhw7y6SZGvHrvJiL34MmTGWxRnhskEycLDRXw=="
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Initialize both distance classes with the common terminal price.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 580000
attribute [local instance 10] Classical.propDecidable
namespace Invoice
open Fixed (end1 end2)
variable (q : ℕ) (B : (r : Bool) → Ranked.Library r)
proof_archive 1464 "pVS9btswEN79FDdagGCknYoA6ZAWqZd2cMaiIGjxZNGWSPlI1kmKPkvW9rXyJD1Ssi3LLhqg8EDzjnffD09UWEJLukGYaljDNdxpA28z/vMZTYDrmwlAjR4kNTB1Mf7B1qExnIGX51/aaK9lfScJtuDyMhgQcPMeTuMvz7+5zQ8IrZIeOeIpMOBtWjOYdmWpcIkrbYw2qww+kVQajZ8FbrbveK8VOohUd9pX3DXSK32kEynqFCG9qg6hNfyc+AotYdMpFa6x1ldngu/7cGfHFm4jTNZZwFJJO0YWeb9GTadtDbLaUdNE5wsnFqHmqr3yy4Jj6Qg91cNpVGfD/brjCMtHPquNJwsbqOEJdlBEjElvB69ONy1YUz/C18h1YXd5Kw3WuS5F5JWXmpwXhSXSytI3LsEHWXiYboP1KFqyKvA2aYhk90DvOkUh6kGj3kCYOf2EHfvLqWzmSRrHWW1kLZQNyzoKGrZl9tnIY0o2XjL51OB/jNb/O13J7wjzuO2Gumc2xhejKRYddD/MQmnCwmvLRmyzg908bPOZkw3m89mKbGjzwYD1fDlVSjofQu7Iznwc9B0xOArqr6dB6QIx97+eO34DAzdbwlYSCrvhMzE27T+MLH/VqUhd8eNTy2CK6mgknytl7ZKH6c/wDkaPwuSV9K/g6mBThyfYVqPYqUVao6mH8TjBm/b80mZXISGDrqxVkbHzknz/nHDYqhQ9eWS4jjNFhcUGB9n9tMSkwQd/Nkhi8GP6Pad0venq/gA="
end Invoice
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Normalize indices throughout the two binomial background recurrences.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (roll urn prefixMax)
proof_archive 1552 "hVTLbtswELznK/Yo1ooRt4cWge1T0VNQFL4aqUCLpERbIl2JspSgx6IfUKA/mC/pLvUujATQgY/Z3dnZoYRUIApeQ5DDPbz8+ssgUO0KXn7/aU/uNzcAX7lbFjJGoHX6IvEQVGUggs12jlYIBsziLxPQBKBgLgQEtMirDHII8IpRNVvEsr0ghIYVg4SxG4HMyphn8rOtDQQpmJ7gQKdMtXI7naRujDftsqwO3YIwD1I5WEHKMDmD1OfmF1nwRF5pNzDIYlprQqPn/wEMAr1yH0FhVd0ydlxnbcodd5Igg6wnXH0rpNINbiYFpkxOmAcE3LXd1/LsZsliuJ5umsQzwKHCiUGMmVwqbSFzEMg/kj/mSk5ao+MNfNGNFMu4sGcI3n9HwQwlPzyhCnHKDRUwsIAgWMF6vSZFb72m2+0WM2wgQmBRw34+HqwbCX2JzrYOZ0PBi9AaGaGkjxSpspEvauv5vmLM2aRaH+ftNJBKVZhh1/egjahip63B00QalCzTz9qQS2vtUkT8hGdZWPIskaF9WcUxJcH2tt7anRD5u1nBBXRO1otVbw1/x2DjwwAjppwWE4Y+yKNIvAd8X8sdF7pZ+pykkk7xe5yr42V8W6DjIJGv0Fb177OhPhVVbxiN+jiTDY+PbJCu1PkZrMmeYN+aBIGRbM7ciBAfXsTL0sYjwc6PfoKvz82T6u3bD6/bfyIaxNQNTB27yqkLCPvAsPN72L1YWqL9yGlhZ61wFNF3QIP/34V9G94UVxsZ7Ddt4W7egpoz3o/ijIL51z7I9daD96K1PwgFhDphxUMybPp6lVE2Ex3S/xoOyVXhuu7/AQ=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. A forced integer quote with a shared anonymous row beyond eight active visitors.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (roll)
proof_archive 3166 "zVY7b9RAEO7zK6aKbGGdLhTkCDmEAFEhFCE6FFkbe33enO1N1nu5R6BDCFoEdRqKUKai5wfkR9wvYWZ3/cpDlygI5dKsZ+fxzTePTcwTSJhQO0pEHLwEtmBH8UTMYPn5Gyw//fDBK1BoTlvDNYAyYhl/KacFFODFik1hA+0mBQgYPoUElienRSCWJ798VOj7azFGmBTjgiw8ha6eS5m1vV4Z1IRiR1yxEcKKZBGDuhhGBH0TxmsSSHwT1QQ9nIho3O/E5KDrqOM6Kn4sVoPJuAaGRxj3SrHgTjKzkkSoUqMokYpofMN0j8Ux6i98INAFgsZrAJOJud/LOIoHvhGDy9He8EO07MP6OlSKC9j0MS1wP68pwsbmo4qf+hoVlMyyBgeqWRyiwlH9SCOfoOorMeNxT3GmgFiaWeNysodQkKEFCENOQ7t/w3DQ3JG3rpKwevsrYCVKFtrgYoQE9glLl2ojJF9Z3R+ZbUP6VSRXjagwfOI3bXLPuoSAYC0i8HKpxREnc1IIKTeL4EImLr+Vhte20M0t73u5//MYgGqF7K8g0nZYwrKSN1vADHd78lsN29kUOuVS8Rz2yP3x+Rk24bv5Af+IC6Dp3hnM8eP8zHeia7GQyhwzjGBo11IExnYIe3MMH7GSlyjbfoI1TbI6uJmXUGYx+n9mh2foDv3aGIPwmQZL4hgzTOjlEPkByCKbw3ujHrgVHZiEAouWkISGoFCJUap368Cu40Pk6BbviCGyMywIt2ozzl+wMjVi97bst16XffO6dPlQho9WJs514N6qcMGVrD4GQZONPWo14YGB1IUQmNxt2vzQqonEWeKBBLtrlEhCzNcPXpdVeo3RPIgtTbsXalbmjKbhzpvO4PdSvLBL7sECll9/YoM6tm1TtGpfM35AmOPqyu5D5wT1VpZATV3nUPvtXtFR/eA1dnnvLYvFrGc2BtHhxr864jBXRxx5OhrUyPKBLCG1hcIiCM0DN5SkZCrE7JWpjxvN2kGZyilYKjaRq+943oYBIgeZ8xEL2hQELppnjDo0bjysTfymknDFDGZM0T9H/7CeA0RcgaH9cVUlm1nyGtVkRY1uWJ5L1Ft6014hdTjiFxu6m/1xnT0uxBR3HcIeYkrLL6fm9LhKlLQ0CvrmStdK2ijd6s13U2AbmapnKakm4U5dT+4uF6Dm2e4jJEiqcKTbxRjAVOgU8g856v35DXzGIlRoL4Gw9Zf7vXKe572Md8pnu6ujGDQrmCpr/VYvZjyhJENA5pFhDA/h2l8="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Triangular coordinates for a packed pair of active output populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
open Fixed (roll)
proof_archive 1659 "hVTNbtQwEL7vU8wx1m4jslsu1RYkuPLTe1UiJ7Ebq44T2Q7dZdUbQuWKhDj2ggQ8B2+yT8LYTrJJW9ST7Zn5Pn/zYxeMw7UobAknp/A8Wc4KNGhaiA2cwP7zd2defugd+RIiFRzEed5RGxfiI0RuU7USVNjSosBtQgh0uNUTuAiZFRmDlwheBfDxk+DVPfAKwcceXHNumH3PIdJI8aquJQZegcTDmWZcbBzlDEAyi7iO3ZFcxUZ8YiD9ggF5rQrQh0s6xSGMYACMfccTQU5g9ICYC20sIVPKjg/Xzk18GrZuJhmM6oFXOwLTZkjQiXR9mvbBSZqaCCSeuimpYWbCTkfV7iiTA5oi2iOFMqJgj+t6rMYht3koKey//kQh+9tffa6w7rXovkjOKx965eBF1qHDiMI7Ha2rlgblRXJaCbkdK+PdZO+/fIOzWm6J04lrEBm9EcbGmqpLhj2MuaT2LW2AezLTaEaL/2Tc4u51jUWZEg4C5gkB3iqo4PTFYK16K0Wrn6LeM2RLQ8BmDBucUXVESQjY9gwA51E0Ksv+7jddbPZ3f9wO4xdb3C+ekUX7uItczGzJas0qqFiVMQ07BSLkeQMRfhV4WrsJ392v5Q3sGp+9UBb+/vCI8DYqNDfYslvAwSGHQ0hIodVXy1cfb027wsdV4xMQi8Hje+Pt5aJCuYNYoXLZFqyAXd+fG6e8070bT2SfRphgnBU3O/d6GHRH0/kKZfPBTn43EI6gda8l2yJK5745V/ix4r86lPjgkYMn8wV330vpJ47Os9HD2IyHnnrTdmzKvCkFaqF07JiZYn3P/HuVNjVtnqc1TyWDMk66n6qPMWV9jcxrd/E8QflQV+wSJ66PKONlnMDLlDigvobzgJhnR/Q0G+Iv0Mk2NLcwgjlgNHTNCHWJn2ytUsMkh5TM/gE="
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Form one price word per background pair, retaining a carry certificate.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
open Fixed (roll)
open Pair54.Flow (force)
proof_archive 1510 "jVTNjtMwEL7nKeaYLFZFkbhULRKgvS1QceFQVZGT2I21jh0cZ9sijogHQOK8V3itPgljOz9NF2l7iDQZz4y/75sZF4zDjtqSmbcWYgMLeKe1TCBWaJ5+/EarReu9FqpJYLGKAIyWEuKP1M5oUYCCeQK8VVDB6s3FWdWfUTzDTACuTc5CQNNmGEBDQDYm1yVtWAOmPzr0uXAZkIWAo8tt4fT4h5LD6fGvszJyRCsqkF1TG0aLL9oUV/Ib5DBIzl1wD7LH4IGXgts7xq1LxbMk8KlaCXtR2BJizXnD7CeOFdx5EmFBbVgFnFZCHtNcM87PIfBgwennL1hreUTXDl1rRGW904ctPIQuOZRyCBPYwSpoo9CPgIVTpI8DgQGOGmRHLCBU0eZWaIXBe2FLdH2Hb8xo3wEu/X/T5jmei7LnbfawCTeSO9HYmaFqx1IXFv65pPYDrVNa10wVU1+uVTP1KCFJ11LvD1ne7VF3ZbaBb+nu+j/tFyNLFWRIB7iiDPmOU69/aG3Kvj4/Cs82IMyVH5LW390xmoxPPM4P+GGBGwy9GBDyMhn704iqBq2Q4ybcQM6HhvTVUdAHNvtMC3GY+aVCUqRbq97EFURz2xfd+ArbQYxQHptYXbEYnpzVlspL5qsp43ZgUtIHBrcQr72QbqgXXYU1JgUV10Gh1Okz70To0PpQ0mHuKdySoYVPiOyvW3HPpKb5PUMKTr+nhM6ejCmls+aECiMcgovFDsRtUopPAcEvdT/EdcEbY1Xi7yX+tXDccEN2BuZooRjsYN1QRMPkozjd7CyXS4hfz1/dXDwwUZj4yePkINV677Bso38="
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Read active-law records with a common-target projection and explicit range checks.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
structure Row where
  r : Bool
  same : Bool
  n : ℕ
  x : ℕ
  y : ℕ
namespace Row
variable (R : Row)
proof_archive 1304 "dVNLbtswEN37FLMKJEAQnMRFkLTOot0WbaFtURi0REWEKNElqdhW212v0HW27bV8ksyQlD+FBAMWf+8zj8OCl5BXyvAWoh4e4PD7TwwPS8hVW0CW6hlA9InZdM2/43TnJ40qoIe7GK6u4LS5P226QSGe/am7OAarOz4rUEzy0p5LwRfNS7FDTZQ6vPwdoVjcI0cyOIL5pYnDyz9HrMVTNc0c0IY1nFTmyRxxg56XuV3cjor8X8wg2BkOUYc6H5RoTTwMKL2ya6EGCctH6HAQjavL2PHkquCX4auyNNx+Lp2TKEtdZn1MQ19l75GatfUlkqyabg2RVRuHztLW4ZxIgD11TBcXOAxIcotOkWKQC2vSrwXdIUli9F1DtlwPSO4HrCigTo3oOUj3ickEtgpiAUaOlkIbC9fIs6mY4cb5rgN0CibHYXICdgzgMpmzvmRFI6zlWNoWc/kokPsUDk1TzXOIGmXFMx/ueEU3/F4pGYhIM6KNHrdUTbv4j68kS0Po5Eiyllp3Mb9/gw62M1txpXkDXSvsCp/SeVOd3ZJjpzPB/s6/uSylRuxiZFy6I6NX1E30UYydjsWs9wjVuc8RtsJW1Kern6ukStpkl+ypX9+9fQRdyqNfVxIm9iN4/AVRhaOhVvTjUkE95pYHO8d1XxLWKfBuwp1M+DyaNKLZgGrlHr46mYS5R7sixoSuIsV0MUW/EBoA59+AWaiQgO9Ybqm6Kr2mX+K/N+5L/zf0wF8B"
end Row
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify integer convolution by multiplying one preprocessed word per active law.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip.Row
variable (R : Row)
proof_archive 1380 "nVRLbtswEN37FLOUbMFwgmbRxO4JgkLIIhvDEBiRsghLpCrSpS102U0P0Bv0ZDlJhyPR8SdtkHhjc/jezJt5Q3NRgNUboSDq4Baef/6O4XYBX5mdVkxx6ODT7PPNiCPMCbku7SXOlLKwD3TXwdU1YVmtt+oMm2vMFz1M81IbX68v28UxREPqLoYZ0WXdtNLzHfLvpbEhyQjoOG1FDlGtrfwufOpiqyCDxZceNoPIBzoMKQwiB0go4xwD0UHzvSisFzSIxep0V28rcJLb0t+1TG2OpOIHHElct9pBlKK+VFf7+P1Se9py9SL2MYh9hMkELJY2FbOCn2k8F5XMYki9LFsK3YqapGU1M+Z/+qiQ1ZZVPiN1k4KL4fnXH/BcgjoYD5jUa3/aI0sqvs2t1ApvnbQlhn6AkpXvyaBxsPTJEqIlIdOKULgBBjt1IMvQal4ytRaXQj4yAZROOQHn/dLBBA7bNR56IVTrYEnnjDWNULxXnNFmJLgqGe7BipBix3IbNiirROYXCVsI2+JD/qulMhlET3vYqkJXfHgHd5AzIwwcdj+D+V0/rTg+ta1h+eZN2zwIh9IyLnen7i2wRng83rwT5Ls97NlJrkVRJEPat5z8l7aPGLoIdh43NTnmwnw+h+jm6nr8ylO96P/gex8Oxg+n3nlZBvOTkz+KTHxLGv+uwlbQnLSq9rDEcYpd4legE60mPv2gsqvRXw=="
end Ranked.Strip.Row
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify that the selected convolution field covers every term of a sparse quotation.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip.Row
theorem member_le {P : Poly} {k v : ℕ} (h : ((k,0),v) ∈ P) :
    v ≤ atPower P k := by
  induction P with
  | nil => simp at h
  | cons a P ih =>
    change v ≤ a.2 * (if k = index a.1 then 1 else 0) + atPower P k
    rcases List.mem_cons.mp h with e|e
    · subst a
      simp [index]
    exact le_trans (ih e) (Nat.le_add_left _ _)
variable (R : Row)
proof_archive 1256 "lVSxbtswEN39FTcFUiwIRccAToEWATwUhZG1MAhKPJtEJFImqSp23K1LP6Bzlg7tF3Tvp/hLcqQVyI6btDUh2ObdPb57fCcv0ViswWhkS2s6L+FuAxew+/LtMySSfl3ny5ZbAYk3N6hhk8IEvG0xhaSl8DujtEvhYgT06VAtpYcNnEOrladaS88tPWtIrvPWIbTpAdLu6/dYB8D9zHRoKWa5dhX3KEIFr02rfUilPxS5GYqzV7TpGotc9OdoAk97PAiJzWOA+E2gWFPMdvCRiBA5hqs5bRRrVnKHDnjstZTGEfzTZinx969YzLPSaMHC5jyeJfknhGk4oFeKmEvgMcabplpDjXWBllUY9ywulEZ4r5zPKcJq3uR1Y2F3/4NloHRZtQFiCm32hu3uf8aiUnK9REhOVIBxIG0EHgmTDcqds9ADG6hexT7/ihIaHwSk9nphP3Cfu7ZgXAgSTpdYwTR/Hda+O5LoKtsfnvG9QnZR0bdTdUPyzUe+t5wwnhWUJ+CuI05BkCPbcVErH3zQveA4AnnGZV1w1+Aruhyy9x8cA136jFeUFm3pldGE1SkvaWsLWlUwuQS85aWPYmzQGrrbKPEWyByO/N+BkpR2dHdHHZ2dnQ7Wo9mINMhYagrPlQ7WkE0mV+SGQO6tMVXOyYS4ij4ERmt7SS7qyyr0MAuZT5s95POScuOTSWZx/eMM91rPAtIY/muiZ2nv1Thre0CaOFwsGA0TarG31CB/8GGFwY6QkOayicAHrzO5Ir6jBw=="
end Ranked.Strip.Row
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Price three displacements by a single multiplication and certify the carry bound.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
proof_archive 1711 "jVTBjtMwEL33K+a0iruh2i1FiJV2JeCOWg7lsCqWmzhNaBKHxGmbRdzQSty48Af8A3c+Zb+EGdtJtukicWk99vjNezPPCWUEn1SSyxC8OSxgCVcwV2nD4Op6BLR3fg66FHmVCo1JU/Au/AsGCzY4mLmD5ShEyKrOnoN3gAbuEPDh20/Cg3dCT0SIldrFwS6zOkXghrE+nMEdG+lYqlJmjiDXSov0hCayBHBHTonJYHDttlEDTMd2vcD1zK2XxGndIECVZAWoPG3g1kL4JoOLopB5G1RxEunVkNReleHTnAoRbJFMKcLkcErt6NQyPNqyRI+2Bnxbqjan5eoiQ9ZP8lAefOw0F1WlghPyYbJJ9JC9t+1GZnQIPVd7WQ4lbFFEezTHiBS08cLEsy5eYvwkd5fgB0pGUSvBBlaBiqJK6scSyF7ygM4LkHkBPVnyK9knFbmzmIF4n2xiDUVvrX0S6hi2rduqeu36e9k7zhXg8vNxja5yYfTb/tnbxSONQSzyjcStm5sb8F5cTsdbBmdnZ+BNP2IEz7AWXueYWu7h1jyHHA2+V7xQe46UuMolVueZCv1jKbQbJjtK9CkZJa0IJ0pNa0opUH2JVN8olaLGvCXv1bh6i32vcG1s+7hzqdSwIwEbgU0oX6MsyKEmMart5zqVmIMaZpdTal83hq615jFUBZH4QGuDQalaFRQwZizVXUCsVy8Z7PrO01W+VnX+Hyq+9Cq+koudg22JGMP2/T98/wVUCcYDeS5XYu7gQV5bMWM4UTN4FvNenKljBmAyLcIT3xhKoZmtGx6ISlYQY+cHzBxn7DQm/vnd+QRngA6YZEWJt1aGiXMbN1e6mfyTPjeXCK93uf9w/wOkX+fUBYsqDwSTaq4ijjXpF1HjifnmdxOkI/sXaWQQ72jY6wZCGSShZM7gNMQJ+jYSaSV5EkWGv5dpOJJE16m4Le0JjbAIypkrGo/+Ag=="
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify one merged active-price word against all charged sparse rows.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
structure Triple where
  a : List ℕ
  b : List ℕ
  c : List ℕ
namespace Row
variable (R : Row) (T : Triple)
proof_archive 1258 "bVTLattAFN37K+4qSIkQxDWUGkKgAZFFKcZ4F1Ixmrl6xJbGHo2i+AcK3fUj+g/d91PyJb3zUCw/EEKaM2fOzD3nSgJz2KKqK61RwPwOljETfrSKGVxdHSPZGcIngjSw4VKgEWi7+hMEy7iqt6pqtFEJj8fZyZiHVqLVqlpjC0EHc3iQVdOGpDcB2KCG3EgLqWlvRfcb3Xuj0rUIXUik3B73BqbXuT3mDczsG5/oEqXCGrh8RXWkHpT0vowP9a/gDrTq0AgCBIymtdRsA4FAW58t5v3XH5j++DIjgewCIxsxnA6/wOJjnbnlLePBghV0dlYhE77ihiCq1/u8MtZAtvfuLKzx22O6n0tcqoWSPSwIa8l4kM1mD08fhUdfpdzErBEp7lJjwDMwDSWxFeZVgyREMGtauE8hMNukmewaAam9ghfyk+wLEp924lNObKGhWXWfGjP+/QXVw5Pjp6IqKv1sa8c3xjV8Z5paS6S0HT0gOB0vY2oBv3UZ38a3LntrsuHW3cZw3SPXMD1fMqUldKKL9Nkp3ZLPjm2jjN5//vaWp9TyroqSvSI8QtDTBvVZ6P1R5MNkMsbh2sML1/q2MhdeWrO2JbwPYxfFaQmqKkpt0ggM81vVakrzg04sqMPwcMw1M43xSAvYCMwGMBuBfAC5BXnJmgIP57eZmy9vhGSh/QJHyKHhP3t4YdVkjQVzHo9a01vdSyWiJLL1bxlfR4vIe25n3NcQmV9ONPQK7qLBGNy5WOg/U0z+Aw=="
end Row
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Consolidate three rational charges with a seven-unit ceiling allowance.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
open Fixed (crop)
proof_archive 623 "bVI7TsNAEO1zileuYwghihQpIgWgICouEEWr/SW2ZHst23FsEB0NB+AG3IGeo+QkzK5jghQaz+c9z7yZ2SoytjApVGFzLu0u02AaDeY4vH0EZPTQQXC5w/snfUPy5wvIdgCoSGRbQxzGmpDpy+sguNKBJ3KCTSNUBfYkqlG6S7iOa54YcPBgVBUiK8FkC5uarQgGVS/EpjLODFe2rPCiISChUHeCXsEi8kQ4GcpwOlS+U00yqRlwFCpI4qRXLSmY9kHHPwY1IbPfSWTLlShNiYimwxg30JT9/oLI86SFGyEx3G64G4S8zmwqmibSvnskaoNHV/AhboweKRMnjuYq1ifGrWP82TbpPYF3Z6A8gfdnoPJgscfKyRFaX/xnnUxaZ5rSH5OzzNRnjsFs7Sv6kwy6ymVk94QsaCf9sRzJK1qCxe6N+I2OEXsWiXTbcsd+NoX1D6GM0xyr5XrwAw=="
namespace Row
variable (R : Row) (T : Triple) (c : List Kind)
def fee (u : Coins) :=
  let f := quote R.r R.x R.y c (R.use u)
  f T.a + 2*f T.b + 4*f T.c
def entry (r : Bool) (n div word : ℕ) (u : Coins) :=
  Nat.add (crop div (read r n u word)) 7
theorem quote_le (u : Coins) (h : R.permitted T = true)
    (a : total (decode T.a) ≤ 2^94) (b : total (decode T.b) ≤ 2^94)
    (m : total (decode T.c) ≤ 2^94) :
    R.fee T c u ≤ entry R.r R.n (divisor R.r c R.x R.y) (R.encode T) u :=
  combine_cost (R.cover T u h a b m)
end Row
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Compile active-law packets with their divisors and triangular indices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)
proof_archive 1137 "jVPNjtMwEL73Kea0srfFotmuBJXKARAXEIdQ7R6qbuU4DjFK49Z2sq0QNy48AG/Ak+2TMOOEEqoeONQdj79v5pufyCxzuoW3MkiYL+CD8QFYPJ++/+SjXBdQmCKUwGqYRx/BPsogctMCI2PbVMDUDGre3WWeQw0zzuE28nfSYUwPAQO8MzUkiJMH4wfxZtfkGCfXXrSyGgc6+9zOh0+VDZRfwmHAUTeYZQwqQf8YDn0q4/6iM8QfB4yukEiaoYRxxsm8IfPIz0MpXWFZd0in3vCLBXhKdYo/AiisUxpYrJjwhOJQNDUYWLzqnyOLfF+iTweF3e3+7hC3WnN8eR5FBLu7ty4H1p4135dYS2o+lwFamCYvIjqTXl+GV7LOEciSB8Q+m3ZzVZZm7RD62tqKU89OPNag9caa2veVpfZR6Dq4IzjsIDulahH7RyXaTSdbU+QUQyANAUu0ls7sKo0XRYOPG/be1Dn/RywlEjvttiYEncMSrq7QBbGGTO/P8uIGGm8dUhxg1FQc8IeTPCcN9LEUq1A217Dko1Bq6/Q2NmJT6f9XPGjO1179t5iSlXiL1acoHnktLCC4hqJIerJB4lblupMgcK+efvyC5OHljHcBsguobIBCNRcQaoiYx0ipKLTuRDTxMY6bWpUKGnRDu5EdEevNdge2ro6wIukT2gaBC7PR+w1pn/SNxPsaZIASOe4RVhRwUoqpSPBM1ujVB6kox76xQVNH+/QEmsYPUo1+Aw=="
variable {r : Bool}
def first (B : Library r) (s t : Fin 2) (a z : ℕ) : Triple :=
  ⟨B.same1.pick s t a z,B.same2.pick s t a z,B.same4.pick s t a z⟩
def shared (B : Library r) (s t : Fin 2) (a b z : ℕ) : Triple :=
  ⟨B.two0.pick s t a b z,[],[]⟩
def separate (B : Library r) (s t : Fin 2) (a b z : ℕ) : Triple :=
  ⟨B.two1.pick s t a b z,B.two2.pick s t a b z,B.two4.pick s t a b z⟩
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check all compiled active-law headers by occupancy class.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
open Fixed (all all_true)
variable {r : Bool} (B : Library r) (V : Data)
proof_archive 927 "lVK7bsJAEOz5iqkiWxgJg0SBRAoipUoRKVH6wxzhHOuMzoewXaVIkR9ITZv8Fl+SvbXBD0VI6ezZnbmZ3V3LDaIiSmQGz2COZZomPjxBn6ePLx/zBaJUr2EIG4Y+wsGaGJnSr4l8lpmFl8FS873SmDCxRN6QB4B1Xafjtwk2IslkIIZlkAf56fgDb6MMFZdwGsQkfpwqbR+UlhgT4jCSALxIJgleuHFc856S1DpXRBPIfZ+d2YPSf/tasbOi4y2RFtplFMPVsKwBkx4ctBPK8BMajkzUuh5lrtwYDbnukYDfiWvNXgaashacNdsKI9eXsCsXl6TayUL3to+bG87cH1xLSu6EEVZeFZuwWGtdd1sZvfXmwlMQxJlhs9dQWNzyrzcbKZ+hkiC2w3B9KnQNiq6h6sgdqXURy9oAt7ihXxZz1cG052B6dhC3oVH8L1u9anypFmc+mpPpGufm6mYGGe0ysnsjwRFojXM8mnSHw1YaSTpVfHdbn+9OI+jM/Cy8gLuJQfVku7kZTq/1Fw=="
variable {B V}
proof_archive 892 "rVKxTsMwEN37FbeRCBohQB0quoCEqlZiQqhbZIdL7ZImYLs0CWJj4QOYuzDAb+VLOKeJ2qSo6oC3O7937/yejcBE4RyuBQaP+OCFUmkDjoB+3YIruHfB0WCodyNjOHPhlUEOKdXF++dbB+g4glF5CpfACCxiKthxDsXHF/Rsw4JTug2yIEINysL6JVPLeBrhHZIsKYHVWU8fgFELhP4AeEbIhBtG6sXqW56oMCpWP/bqlhkPU6mN9vHZ14sg8JPQj9HPUSUgmBfjEZEFe0EYWgKLIr+c6whvLW0l7QNFsgRJK/ZID5I5TplbM0cN5rAC5xbclQ04piwwG+gIRNoxLY+fmFSHWMxLG7I9NvOq4BvPeeX6hVsR/nLeEXZqtt3ldR5mKeNWGvUi/5nIhjw7nMz3xmk3b4d5fmiYMwtuhVnCxw34aCt7gndnu4RJgzC2P2DnX0xAZJ1f"
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify fast quotation by packed headers for same and distinct active groups.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
variable {r : Bool} {B : Library r} {V : Data}
proof_archive 1422 "lVPLitswFN3nK87SIsUkIXQROi3NlDIQKIUZsinFyLZSizjyVJYTO6W7Uui2MH/QL8uX9Eqy82qm0+KFdZ86OufeVCwQyzx/jUBjgmlR5AzBnI5vuOF0LGHIeCsVRmTV4NiSvfv2QFZFp+tCqpJhctUDkqI00Ah4f0vRROQ55rANBggWUpfmNi9MG+aoGUPVS1sA038F0FBpfAJifQYjFwaKjuD9uL9tHbrYWNc9l9qhUK4NtaP4O25CnqYE2T9AnYAf2lqGNXskPvLxivVMJgotVrjORLIUaeiIjXKB4MZC9F5MMT97FkEAvhxx+/WE2yDjZAzwApaPjJ5GL9ti9+MXnltHTY6aokmT5KIkfJQ2cT0tgFu+EnSnvc/fULlKL7pu39BF9jJa1JH7KkIfOvVcJmEhBFntQQfTsKT+w3DNc5m6hCBukIpEpoL5ZBYOu7zRE3nHPcdP5V5ie/ofbJ8M0hnjdqTea7GQNXbff7pJ89hOpYhbIz7oErfKjLuCS+oEWUPe5tgbH2t2tyn2knUwSYdFpbAkSa5e0swvmb3HlaDdoIOafymiJYjt0Gd8LTCz5k1ot2KvbuwFRmazSrm6R6HyBh/MRqo7UZpndkdDrtJIfI6MrsRHcIMZJVvClOjWiaSI3FbR32iuSryK/AodhusPdLPDEJhNMTiagQ6aGyd7xVbownVi5zZruT8f5Fk4ahsPH2vsoqPL0ZZrnzO+nGNvFjVPjMfkKYi0/JQZC4KFnonLwd5v"
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Price one directed order pair and its unrestricted fallback in integer units.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (roll)
open Ranked.Strip (Data Checked cycles billA billB)
proof_archive 1534 "pVQ9j9swDN3zKzjagGFcP4e0uaHt3ZYi6FoEhmJRiWBHykl2nWQuCnQt0PmWDu3fyi8pJVn2JcXhhiJATFIk9fgebY4CBCvRQmJgCu+0rlNIBJkLg0Lu4fTtB5y+/kxhOpsAlFpxMJTQKpAwuwYBp/vfMrs63f9xdUyahZElgkgnzQa1wW1oX+Dd0zf0SAx1ncEnpirkeamlCi1deDqD1YFw0P24b0A6SMz6mrdvrsHK7Q60qg/w2bfKHN6iMS0GS7DaYnbZOXOYcn9GMEM6NQaQIjj0DJXDfBnXnaLkjBvW0XM54UQkU1odtro9J1OR6eejodePEWtLVuMHagrJR9bk27aGF6Coxui6DjHGOSh4lkIk32MU2hA3PsG2K0qQIYHHBIDYcOicLGiOVy/z21p3ebnR2mIoTEYBZEqumw5ej+F1Sn2v0lHbYeJLfZ8c2mMbCTMEwGUOurdq54jmw0mU/oHGQ3l2URT9xsisp86J1ZMUTaLCmR7JEY0uKG0QNm5tVDjb6a6giiWlG1F7vQXi2dAWGnJupYLn5FXD2OQcoSTqRk6mNGeDvfh3rSwr91qhQrM+gAW/bukQaGKggiNd0+GOIq5j6nFYyQnInJrOUbVU9uCuaST0Pa27dSy67aigDvsxrERoOs9rFA29C8bjrdLxwMj1Zjypxx1wt3v5HwPg4c192QxYxw69c/EyE6ZzeV1d5vIzj+FctuX4fUEs1v8rhF+CZENulQtpbAOn77/ItvKIcVu5NFg2pJNrH9NCCoS2wle5teiThnicdcO+INw4UkYRiZXVujeDPo6OJA4dlaa96+i7hpjduCXEPSMwfnXc+AUk2nA0hWHKuwWNl0tl/o2n7p9+m8lf"
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Accelerated joint quotation for one common active group.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Ranked.Strip (Data Checked cycles billA billB)
proof_archive 885 "pVJNaxsxEL37V7zjKglLm0MNhhxaTH1qCSnkEsqi7I5sYa20lWT8ce6lPyD/IL/Mv6QjyY6pMb3EC/bMm/fG82anIwXatBQCKo8JvjhnBKoZhzPvVgPHAZGzr9rilrMlx/eelN5wskOLjoH97xeByd0IMBShUOmUQhHBQ/OzRKFyY05FrVbGMDu00tDUrS0+ovouY92vDMYllB3TFYJI31EIMeryrNHLf0Z95PBB2iV19Y/o9VBPZZTvtWDT+Ms66B1d7w7Yt4TNwL0Y0Io5+z+v+IS4IMtIxooEd/iQ4eNqfdEd15DZZALhWRvzmcuPpVwr7UM8dtnx4Loj/mPWiFGRZG3PTqrLvUUmpE81xhWkdXbbu1XisSasaWAntSEVayV9Vpxgr+eLEy5G7MF56g82mjm990jycNWCs6PXtMPil9efy3GtWzrZOt9JapZEl+2nd/S8Tael+wHOmi2ecsObwr/p+Noa+vUzrXMj28gzb/h0Wu+GpnfWvd1hY6gpPypiXAY/3GUqlfMkSktpzp6F+E+J1/oX"
variable {r : Bool} {V : Ranked.Strip.Data} {B : Ranked.Library r}
proof_archive 795 "fVJBTsMwELz3FXtMRBQhDhwqegAk2iMCqZeqipzUjq0mdrATNemZCw/gB/yBO0/pS1jbaUor2kRKdr0zs96xa06VpiXQttYkySkEMxjDC5Fruopfay2q+JHTDDN4gHkIwRTLU62aCmMDNWZPQsINZmuMnzVlosVkCxmscGH3/hmOAJ+AY7aOmdCmht3HF8ZGbClCefuncgdZlxXUgB4AY8c3ja6Kxq4/wBRs5z3F48B3tMpuFgTO98C+Np5A2qGYEWUFShYdLHrVyFEiI1Y0oW8RkUp2pWoMJkskpF2SEYOb4tJt1fa72rpet1j++Qa9gYVgSaUsJhqipdv6gU4GOkzg2hVPyGQgE08GHIdkNX4zaow9oeTk5Q7Xi0ia9yI+8iJeYhanoijuk2KvEaQdqJLmJLST8XZ0LCOjQ+TPgKsNmA2tansP0NowLiirY0a0Mxj9zf+vMK1KYI1En/HaWAW01u8iPKutRc7PiB+XLqlbA/z4pZA4eoI/CC64GQKCNCtGvw=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify a compact full or off-diagonal row in either half of the transfer.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Ranked.Strip (Data Checked cycles)
proof_archive 1256 "fVTNjtMwEL7vU8wxliprW3GqWJAK2u5hhVCRekEocp1xE5rGrZ3SP63EgQM8AG+w78CdR9knYcbOtk3VJTlkPPPN3+eZZGjAa+sQkiX04enHbwGJI2lgbUnimMSRqmaYyU+1KxbyvaoV6YekHzq7WogroCcp4CtpbosKemQ1hwDsXSP0b8CsKpjBDjTcvCEfY52mpB9ULf1qckFYwkz6YocCdgK0CP5Z9AVYqApLcMBp2eChfjYBcASVZVQGImHYFhOTigqns5A6t9YjGEHV4qZ2ioBjGJ6CxVWdIzEzj9nSua1si5tWz3sDUzp9VIW7rZjHh0hMzqz+/M6BO2BC/Kdfj4TlMsjW6iSYTjVTZm6ypVBaefTgSPr7B3CjdE2ZN3Qt2tlFU1vG6FcickgMpCWmgYjzcw7XcC3itytEw9sFWLeBdRnGuJg55+IO9OitLtGnZQ37ZoYeYP/ME4kz5sWhKTZ0YGr7Z/yosrRrzOjKXSSfiZlJUzhfw+smPtvCQPyPkiSXPdkDZ0oh6VKrUBW3tUNnSU5thYcuWE8qv9I6tYa6BvbuHvoKe5FOsdXMxYUg/eCovy8mTrktuKbF42LdnTu/y1HTCQYwbi3ViwsVIx4ZJduBUfEym8HNqzmO7DoYBjTrceTitPPgxf/AstmEU+sz424Nn5sonYDu3BffUI5UVmxk2OgUl18YSLVVeLo4aXiT47LC21S0ruJ08mhzmfj07A3303AQtpZBd5dAkBynMqfJ/Qc="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify the compact row for two disjoint active populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Ranked.Strip (Data Checked cycles billB)
proof_archive 1654 "rVTNbtswDL73KXi0UMMYhp2KtgOyYS2GZhhSoJdhMGRbrtUokiMra5Kitx22B+i5lwHbXitPMurHP8vSn8PiQ0SKIvmRH1mwEq4Ul+Y8V5pBpOEARkoJAtEFHidUTlmRnBvN6+QtNRT1DRi8ecclvERpCgKlj5qVfEn2AH/RGnIoULn5eocGYzyNmVwQODjC+4wLMQINF2D9TJOS68aACP/TpOFrhqL7W2MwXjAYW4fBebmQUEMKR8fQXLPawDgpF0K4kDXZKxBPU1HNigBo3iXyDGgnqD/RalGHYByueqiIknI9oYYhErB5WOwW7NExmpdK5xjvAzVJs8geO8wDTBJwElgTyIlzWXhnADWVTGCdbAr2wlYLMQ961dUwZFHY/FFB9kzF0GDmjdNLBjct9lu42Ykd9aNef8YzTfUK9K0vw+n2kzcVy1GCEVw8TogHyeAdUxRfwGFXjygLirYwkUSFv933uv01bL7/gFfBw9Lde/IcQr7KBWuwMp3DFd6Lf+9b/wfOi6sTakfP4qTFM3ZJPNqMsWVJtsIADZ/VoKRYwSf3Iu7fxZbfKZvHjst4+Iz2bElzA6eJG5VUMGS7/aLsckB2AhQykLCEVddvT/z/0PB+aJ5ofT8wW8MSncH7v3u9gxdtkApPVAh1jX7ntnsQtc22g+Hf11tGAl0OjJ4mk3fzMKECGXwRJ+raRRnBiRtBC6ftrTUf7pi56763a2129L5zHPMyrVWDg1NhlD5l2Hz7OUjYiTtThVKrGWzuf9E4i+Xm/jeJB6l7Yp3xLyyZ0IIvE7eZArds+SWuqRmXyKxU88vKWHaRxGgqMSe3d9KZkirQzi6f1C/c1ynp6NntltNg13+emJEftlQYqMhQwuX6Bw=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. A fixed-depth exact bit-length calculation for the integer root proposal.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
proof_archive 1309 "lVO7jtswEOz1FdtFhB3DNlI5dorURoq0B5vQYyXSlkiHouKzkTIIkDZA+hT5h/T5FH/JLSlZlpzDAWkE7XJ3hjvDTTGDWFaYWAgVLODy9SeDxSoA+BDZicEEwlJb+RkpCVmtgMPqnauCy7cfTXXo0juX3jFfsofcxwQCkGmTIIQOLUpTyvvfSsjMrjGzMIM9a9rktQXgvdbFS+REmjs2+krWIMYF/gtNh4oFVqA2WLZzcvzUGzUU7lfB5fsvmFK4pxs2R/4qYaEp3NHxby9IofM5QVKbpPwtA0sqGsF8uyf1fGcrqlODtOiX0izxiWqkSuvESu0FQ4UmKuRZKqfdUVpBFV/gjEZfZUlEpHL0aNwnzBEeDvrIXdEGIgtC+rwuMY98e1UnCaFLcYfRmrIbhTNYLpfegvD/PejPOAwHrjQc3gvWXb6S5QG0Kk7wsCb0yccolY8TfzFyaBwT83hgp8tqhbysi3GiVUoxlxbHLQ2Fm4Eqbva+KvGJJ1GFFQhybr6l4b1bzlnlC/7+8b0y4wdNVZtWBxHR7OKVG7+0zVTOSF4QsmITmsLnlLaUotCAYG0rPkakB6nPSZxT4wvr/Xb3JU6F+ZWz10bPL3yG0tDDtFxTF7GSn4KxIKVNzqLKrnV+v8pOrpsfCsL5djadv3k9Y33XZlO/Ab1n3m1OiztcnUVHp55/4J3iZ79iK5gGXuWqjivbip5iIlOE0R6NwiIYvIsW/gW3q0MhbQPaiHZbcUWs/E74gZLnVkg6V9qUXNXl27bSGWOyIngC"
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. A ten-test seed for the existing verified integer root.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 330000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
def guess (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ)
    (Nat.shiftLeft 1 (Nat.add (Nat.div (fastLog n) 2) 1))
    (fun _ x => Nat.div (Nat.add x (Nat.div n x)) 2) 9
def root (n : ℕ) :=
  let p := guess n
  let z := cond (Nat.ble n (Nat.mul p p)) p (Nat.add p 1)
  cond (Nat.ble n (Nat.mul z z)) z n
theorem guess_eq (n : ℕ) : guess n = Fixed.proposal n := by
  rw [guess,fastLog_eq]
  rfl
theorem root_eq (n : ℕ) : root n = Fixed.root n := by
  rw [root,guess_eq]
  rfl
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check a square majorant by comparing one scaled second moment.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (one two)
structure Reserve (q : ℕ) (D : Gradient) (C : Column) (A : Rates) : Prop where
  far : rising (price one C.far)
  line : ∀ k i d j e, k.first ≤ k.size → k.size+i+d ≤ q → j+e ≤ d →
    bin e (fun t => price one C.far k i (j+t)) ≤ Fixed.val one (A.line k i d) * D.ratio^j
  square : ∀ k i d j e, k.first ≤ k.size → k.size+i+d ≤ q → j+e ≤ d →
    bin e (fun t => price one (C.close j) k i (j+t)^2) ≤
      (Fixed.val one (A.square k i d) * D.ratio^j)^2
variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}
proof_archive 1393 "nVS7btswFN39FXeUXENDRwNpkMpJpwJF16IhaIuyaNOkTVFy4rko0K1L5ywd2t/yl/SQlOSkSVq0iySe+zjnPqhClPRe1MK2IjONU8asKalo2oO0oxnldJFSYoG+NkaleF8ZKxa8djBb2lfCihFRrcxW0PSMZpnlThpAJbce2Fq5EGS0oDwDBMNCmTr4lo2mFZ29uueT5Fk0r1J4KqnFwxwXmcc84a7h9pExojAvOzGAmfLAxmjjoaoTgSfTeoj334xYx/m0JSZ/2rbhK2Nj/k5gQFi9i2AnzFUC3dtQ7bguuC1iv996V65dfer4oyEgDZIe736EAiZJNYzM2UakWaB7BoaK493PUYF5Rx3gzUGRG9VsNMa7xuGdFaW8wUFiJlM6fvqGb9d/BXYlHLW+nmFItCZJDqZ23Ib8lVxWucFyJDOEvrG8kEK79G984gEPdkgUDYaarF6s4MFbYTkmmvTq88ALU9iTvqmem/kd/kfqQ0cOZooDGaqY9VRwO375TofxARqD41xqgInfYffsDodgVOHS65epzxBCwXIlb0SRtVyFiAON+4tzvYKr7/H89n7H/9gCOFZwoEtI/z9ZdNLj9iZSBgFEjS6NKqgNB7unD50UJnYfI4ZmIj1vl2xuGl34G0GRn3kF52wIrXeTTv/k+PlrR1qYZq5EzCVu+MKhamZLNRpSX2YO16OmJOk3I4w5LEfrBaedwzlLT1HI0oVtGoWfAPMvUzJttBZLZjFj1w8i/B0YVdiJrdl3LhjJ1tTSSbSWpWksxJfxu/aJj+FFgeJ8GUMRIBM7Sua3ZKVepqNf"
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Apply the integer root once after maximizing across the joint arrivals.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (one two prefixMax)
open Pair54.Flow (force)
proof_archive 1345 "fVM9b9swFNz7K95IIo6ArEbTDg7aDGlRZA0KgQ6fLCoWKVNS7OxFga4FOmfp0P4t/5IeKVFxkNTQIH4ceXfvHTUXdMtmbeyKREFz2n/7RfvvPw//koQediTNz98QNZ4Ls/ukdiQ+qy5TWpOmM0lFb8nS+bvXADYBKgBwB1Hh/C0PgLZfAlDJIKGSb7qSnec6CctXfFxbRZz0iRKj6oRp/+M3aegdqCIkLCWvBRTPz2n5gP3eFm6t0xYWWlM35Oz6gW6uzD1n10qbXRb15ryZjYrTEO4w/IpzwbVlWnPeeWVbep+T+GB2rDMs1aEaRSB9rUz25KA8Ua+wp5WUUb5oS7eNrt6SPjmDanI1r1Tc5p267Z44BUaugCASgAUn6ZL/KFkOhEsSIDhdSpnoQIaV53QacUGReOHajsQFav3RozhsOxxbYLpw6762mNxh8iX6w8QctihG6CLzrHv0H0bVPXsVerzICuXpjowEuhrYPLfs77k9yjana9UBE6/eP/4JvnBNcDaFe5J9QYvIMUsoHXDeOTia0KVZlc/QCNP+8e8UzSQrd3ckNlP6jlUkJNObNl7feAPvDmGJnmUK6vVwLW0ir5jMYyZpW7JnwEKR0LwSw2Bq9BAqnOMrn4L9MpFi07uOr7AWhI/ewlGJsMYTJbpBl+GKw9f3ongjYakHmi3dJMhsbGd4E6Q6uoyIIaV1v85DAPFDRq2zlle5R6m7FM/aWQcTl6hX47YjBGlpXGs6vEXKQ5rbTa/8UeOqafB8QxdhNK4cPOpU1llo+vh2k0RxYDufXMpsrN+gMp5rN0HMPw=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Apply the three forecast prices using one normalized background recurrence.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (one two)
open Live (Pop)
proof_archive 677 "jZJBTsMwEEX3OcVf2kKKKhYsKhUpKCo7hOAEbmwXy6mt2jFKsuYKXJCTME0amhapsPtjT+b974lUGj5I40TowAos8SIaFTlYBUnV18cnaUvqOShtWo7lKgPEuwpiq8B0cjBY3aPIa+MULFWSo8IikzQ6vhndKAlW0oTHIKRRruHnIIerqDLfeB8bsCfR5DFt4GDzaHpFzT/Oi2GG5QOUjNg/mP8ijhiw32GnDkNT87hPIkzJh+ijjfH8Ne3AWnToJ+DACN4fIwkpL8Qu1dTd81N1d5ItWs5nVx06PvL0wQULhHnwvuZX80fSa+Nwy8kLzt+A9fOFDG5r1UCTxD6ZyiKAKafCtkMkah1pFQvK31PnLLS+3M/BNh1O/0RJp2x845uezxqO+yunr7Jv"
variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}
proof_archive 859 "rVJBTsMwELz3FXuMJZQD3CoVVBr1jLgiZLlkk1hxvWHjpC0/4B+8jJewTgkISjjVPnhtr2d2xhsqJMYt3GOL3GNKnFtv+ABJBfPxFJ4hgxUsFSQsp7dETsJGwjtqJKpjxFjYvYL5DGQkVUpdcEQ1sEobZ6yHBmp4f32Dtd1jnvbGAXmEZG3a8E27jLiXA/qVglrwFrA5CCbv4OFH6oXpkU2J+gWZHiUD9+YpgOlLvaHO56BlFp0f1sU1ONRcuFn4JbitbBHOqnZAxHxK73idRa0Vmnwl1QZo1KlyAZeqAxvfQrLtnJZdXKjQnrzHUrMtqzDwjwZGtTqi0O4zCbK0odYGK9K0UseKs3RD1AYtJR9fnBjjrK/P6kugEoWEp4yJhKMv0z1wzDr5/MgrIF923ei/NI5N8p+Xkw30FxxMGz37AA=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The compact far quote pays the three-term quadratic majorant.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (one two)
open Live (Pop)
variable {q : ℕ} {D : Gradient} {C : Column} {A : Rates}
proof_archive 1257 "dVQ9b9swEN3zK24kAUNI082AC6QtMiRAYbSDh6AQ6Oj0AVEkTYmJvHUoinYtkKVLlg7N3/Iv6ZGUXNuNbEA43p3evXe8U1eittjAR2zR3mPSCFtUClgJ89EHG3gP7+CSA7Pkfau15GdAP9bS8YqyLyjUk737+kiWIWupDVmld/aw+/EbDJxzmMfXykS7Tmpdg+WJMwYttJRmQpTiV1WPWXIvJGiFwHJhESxxuKQ0VinjOjoa6EOtV+F5EZ6vOaciC1hvCUpiByt/Oig3uHPvvhNtCbEyC+wCGGWUgjSvtVMZsMJrsZhXpOLbTxL4i/LcqfORj9TRd+H7F6hnUEAdlJ+ocVDzsRNATIqXkjauuiO6hKfQFlsimQvZIofzFxvg/qkGcCrXMoM8HOwD3NaIJvVqPwcX9uKuA0Z1UomQ0p+xkCJ9l3uedFaoFkpCx+FwfDGNVtq/FUimhcdg2mZoU8oNx5SIJZWSYHPJTxhTdICDycJ8fw1LYPW+26SSGuDbtUqMFDR4hno8XwS8daVSpSB3KmhavKEkWZFIFR3pCHkzBdmWVd5hdgjaOJkqrRQWwJZBltEPo2eVDEa6p3s9hd3pArsS7RT4/+wPo8Rt42gL9lomiewHcZJnWzWGhkxu4dYv1iwif3LNzGrdpbiZfRBd4qsPpsgyMv3sxMnZPf2JcxDJzJS2TUrLxfyIeYbLYasiz9F7c+CNn4Excn2UHxcvjCUtrs0qJezWDw8/DYb7ipFR9VGcbr+O4d3T89lf"
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Combine independently priced far arms across the two target order bits.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (one two)
open Live (Pop)
structure Alignment (q : ℕ) (D : Gradient) (G : Group) (U : Sides) : Prop where
  left : ∀ s t, Reserve q D (G s t).left (U.left s)
  right : ∀ s t, Reserve q D (G s t).right (U.right t)
variable {q : ℕ} {D : Gradient} {G : Group} {U : Sides}
proof_archive 1748 "rVTNbtNAEL7nKYabLTkWTW9IBRX6cylqQeoJVZEbr+Nt1l5nvZsmrSpxQAiuSJx74QBPwJ1HyZPw7a6duKZIHEhiZ3b225lvfnZSltG+4NOyYKWOBc80BTk92+poTgd0TOchBQr6l1KKcED4BDVpKI54SaMQwok9OydFgZZvjNSsxjFgsLeHA+v770EeCwaQVcbSaCHljFQEteLT/A+9ykT/Wd//GKRgrFgBBxTM4Xf94WuXGwUHEI9VknKwx3K/JUnrj1/obQJiTQC8S99ugCllpqQZ3dCE9p4DltQ1q2tExd1ODS1liWLQHFjbdQidxwfz4Syu+Q0b3gwnoeN5lvD0P7IMsoZom9NP773viBIh5DVLXQE8HWunydPcsd1HDM3W52+UeXmgcyYBc1TjS2nKlG5bmnd0+wgvaDecILec7jxd2zwu7K3TDMwrq5YVpOUmGwtIi0Q4bEVLBOVMHPElS2NskCxR404Fgr+XIOBlZTRUzhDc7bj3yL13w9An0wVuhDhTfALTT1Ro8YC4tXWX2dTS5QrwPFkwOrTLnMbuG1RMFVxr5FnRImwxJxaziHewrnlRwY5Y0Tuf+8jxiupcXtN8WNFTPDt4RrQH17vwRLJg0+SCEk2HsKCu6d2GYjRjrBpnglcX2GLLZKKb9BSylGB0uKnf9hJPcjaZPSgip6tOwU4hv2al6RTssdsuHhby3N9dTqdOiFGBpkFnfaC/zVdAOslBbRlMpwdWTRc0HKp+KwS56agMrdruSHmtk1K/ckH2xk1o26Cu2ES7drmy1TWo78qdhB8w6ZT+NJZZxpQFWOC28oJp3I9mGPT6rcnDvzRdY2naWtJ9Sz5RuP56a8qFGhhnyjhTxptSLONoUMzR3M9pFW3o9a5MBnrRxmNvcwqH0YsxfnaaEv362TSWt+aO9Id1kagpumfcfPMqHvXGdh9h4pE3723bzI/9dPGAjKZhrFVSIouFEWPBxvhD18VbVG5bZdZVmKZffEil8xf2luHgNw=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. A triangular checkpoint for all single-owner prices in one half.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)
open Ranked.Strip (Data c2 firstSlot pairSlot)
proof_archive 683 "bVJBbtswELzrFXMyRKAV6qQNgiDuoc0x6ME++GCkBCWuIrYy6VBUJN/7hX6wL+mSkpoUyEnQ7MzuzC5VWXp6xq4hCrjZYKvsT9LFLnhzKu5UUJmmGqWyGjf48+t35Fx8v7z+mPCOvFEtcs/FL861ArmFwjhxBZMzoHIszr+pUJQtweJaMAjkCffIa+O7sGtdQNKKias0i6oLWAElZsULPknXn65weSWYk9zQGLyqAvI9z0+JuJcaTbf4rP7zVTtfEVK97i0MNp9nbKZH9AejaXic3aolSdeYOmzNY8PTagpVs3z23OfwIFj3YQ5y7FvwvlCJGej6clroWmShIefpuFiX7VvuvRteWf8Xc49X1dv5RhuUZ/bbmeMJzrZnHGb6u3vzTMVWaTMWKaWkp4d4nUbZR4LEarVCnk77fi24n+SiH3BIS7dahsHJkxsk25fORrk8Oh1b0BjtpKxOxwgSeXmGpspoElkXfF+F3hO+Kq8xNOSJVU9Tojhlfj3Rd1A+vPxqfoDLNrK/"
namespace Card
variable (M : Card)
proof_archive 657 "dZFBTsMwEEX3OcVfOqpkVRULVFEWLNigAuIClRPbqpvUpo7TlqxZwAG4ARL36kmwnaQlkZA3Y3nm+f8/XEhYUzsBojDHvdKYpZgvkBvNsaQWiu5ZiWnCfecrU/ZBvIXezaD7kTnKOAcJxbYuMQPxwxGs0vRy2aQRpDQXxycJUnjMsxVSHX1T4y+n969IrIRV/t+ggPT0glaqEWjSviqoVLZyEblX4gCSnRF4Yf4/T5K1RoEGORa3CSCOzrLceTJnjiEL2no5RWCTznrlmHWYIm8l72rjBB9ZJ9LXd8aUQbOHL2kr45xHZElcYRpD6AP0kLTFVmtz0OPwx5jrQZpxTjI7nPrPr5J9TDh9fvfJnT5+unLSTPL4sqQ7uLXQwXoUpTqMKCuBjGme+GdjxTZmvSrdn7jHi8wve+jMZB3tJqLauLpdBNSqPckv"
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Read the paired checkpoints and default to Cauchy on large intersections.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Ranked.Strip (c2 pairSlot)
def shareIndex (c j : ℕ) := Nat.add (c2 (Nat.sub c 1)) (Nat.sub j 1)
namespace Card
variable (M : Card) (i j : Fin 2)
proof_archive 1853 "pVVPT9RAFL/vp3jHVkizEA8GWQ6LCRhFN5BwMWYztFM6MNuW6aywIDdj9GrimYuJ+gm8+1H2k/h702l3i6gkUtju+zPv9/785pHIlGIjE2UpyGiD5u8+h3jtCytpY0DpNKdTuqSYBls9InlhjYgt7UWJsIKCF8JGIklorU/BXmSKKU6pMGRB5Ym8eJnyachVJox8yiqEysJewrC6qOR9UFUKwMoKY8lmMoeQCkOqduGsNOLAKaMB9WuX/pL6NKrUpVy5XIlp/vELPWqC+LIVznUimaKwXMHZtLAygV1RKtjgvOrcS6HMdlFZJD3C127i+h4NW2cEjvJMzgBwEobwJgpYdaA5AZ+29tmHvg6qFRTERZ4groE+VQap9MMlpW6VPrC31G3sN3W4uST/qkJLS7Eo2faX5gSLVGN6QK3PCZ7aR7dVsU9Yj7ZPm01p8w9fnagX4q0uuAk+rCc4UbnLyjfSjQOdbFIPm3nCx9UqzASFbhd6Osm5lPnNN8+kVZDBkVHNb74734nMp3Dec68BIjnntmhf0GpHZc2UNb6l0EBgTOXfJxwcmRdGTsidG8szClLgDItC8wVAKQ6ZCRHFWcE5pWB1F5qTP5qhrkpWkDYfb5FJdRu6ygqM+IrbgLkamaqLa7riYbqLdl3zga+d0Lo4l0yLs5pJnRmCTuUdTr8Pkejq0N3e/FQm0YE1qoyegO5AHS70z9WREWbGMXwKu7cPbWcyhkRDOgT4Dsw72CmlZ/A55GWyvP/UIQvEu8kCiwtAnu0HMdrUlnNIO8uscWf+QCja6C2i7BfnbYyhj7EYnwpbAfQPO9E7Qz7mAluzGyxAMvFG0gj1/ieWr9uNUOSxvMepJgXUqSYlFbme0as2jde1pdRYnMy7esm8xZ7jLYcbOdYSv6mlMZ5GDx0TlCjORH4sYam7vLgqDXzvDthV3jm4KoztkPH++YNy7Fay9YLinxaK98KIgvp/TjJ2eLsun+6TUUk2WsPfuv9cDyOs67zyER3nbnu4teKgRr1f"
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Scan only canonical anonymous profiles beyond the active cutoff.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (all all_true)
open Ranked.Strip (cycles)
proof_archive 1681 "jVQ9b9swEN39K95IIaoQb0EQB2iDABkatwiMLIEhUBJlCZEpWWL8iQAdiqJdC3TO0qEdM3XvD8iP8C/pkRItK22AxkOOd8d3fHfvxIOgFHOMRKVwPMD7UsTpEttPX7H9+K3z/02eZ71IxAgyLm9xbHPp1vbhx6F7uH34aeIVn4rXQT4X2Dw9Ut5oVYh7sLi98i/4p0eHoHrA9vMH3GKN0MURTnDrVelaHKxNUlxHMIB9BrNxB2FdPeQSbEbFCNkBK8nSTydT6ccQ0aYQzzKwIVcejyLM0HcQ30lIDE4pCGRCYarZ2RSTW90FlCsd9E1SmMsmEGSC7h45xg2wDrq06JzQEedlKFo48tbBtS2t/8z9cBVmokJpM5b6uo5MNRtqO3eX1HasnU5dE637IymiEpGXYmpaI0WETdOde2xsd8i03aFRXZBp+jij0oq6rco7QQ081/7ddFVdc9NqgVD0dBpwVpBFz8kXIjJIZnbUfIK0Y9TAusfBirASTqhn+ljz9jOFwvovtb/w+vY81GdC9w3EBViV5ItWLSeYHfQJFvlUTLh+aZVOC+QyW+FGT80XMz9Vwm1mR0e3mZY1aTbafJvOhXfFo3TpmcGRbwyuMCTMYOWHvKIJJZJotVL98h1HFP79C+UCN2nsF7nO2d1rOFx3OAw7HPak/4wIDGiH7qvaGKx3iabUdVtq1Cl1jTMTEkseqtY9al4Q6va9alfr2QMaTlJM9jlp7zl882O79HHvryrD/6liNRvm04KX4gXNxpjQ4YorcW/4sGRfuUyvTKO0U9glZbEVIps0lmMlXoPwjsxjSgw6nonzouhrgBeFb79fWiBN8Z366y61cvRIrsyubLJPZqHpUKv2FM1tyA2sNXZQtH0842XkzVOx8DUPMFon42vImW/lPkd2abIROLsHplKVeYOe2IW62QG7xkplJJbvYrcSZcoz13yE9hfrhdVLPJkrfyLGvT8="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify both common-owner and far prices from the compact scan.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
proof_archive 830 "vVHLTsJAFN37FWeJoenChTFEFxgeC4wLTNgQMpmWWzrSduhMIcDamLg18Q9c+hV+Cl/i7ZQiCcadtpn0TOece++cU8SkDaWwIX+EDPSK0MjRwu7p7RwNw+hW64ThiOFDTFQw7jPuG71cMFZ45F1PZbjgXXQQtM7Aj5UptauqrgVyGIzQRymLmHWDYMNMlRVGY44tQsS8jyVLBlzsCtcIEpnNfau2hCYaFWpu92JYlS4kxo40qaVdln5+1FTsXt5xuefrlGay5vUc77tB86j8T6KyGXSWbDB29/Hu1Ir8oZyqtR9pE5Kg3LuXhW+XQQlpXRjpqUhkNEO3Bj3+H5K1XkTkOZ/ypQrnIpFmRmyQ4Lf0QiD2Tk/ctMc+CAwm9WyVD4cReHlyOhXSWh1Ozop93Lx08XveHZcxX4yyMvJ2HTJ2z68YyoKsC/8Q/UneVQ8XeAdtqD8J+yiPqp8XSU7ln+z8Ag=="
namespace Card
variable (M : Card) (V : Sheet) (G : Group) (i j : Fin 2)
proof_archive 833 "lVLLSsNAFN33K84yAQnYpVDBKtaFirTgRiRMkztmbDMTJ5NWLQVX4tpP9Eu8naTpg7pwkZDMfZzXpCRRJsbSeUbJBIHECfrGTEOc9DrgktC4iV74sZCVxgTvSNA75RpwK1w0nhICv6Htu8cACs+QdXeIgCuVcZTuHHdSxraUc6EBv2DwgRWpIu146ox/L5VGFz+f3xgKR+X/aNXL28YLnDGBDacyM3PdnnRcRqwiRylywqLP4EOhJ5RG12pshX1b7VgiuNoURs6qIvLkWVsf96HHDzJu+fn6gDzimS13N8b04GxFrMYPjBhxWE2pbKn2m05mmZOuVt8r6Ri/8YDSzppGcgHJJ3aOB+9wTC+P/E+vInFNLPETIcbVbiYowshZocuacGLyQnCCzFyG6zkxNrMDoXrrZormsTcqDnlX613teGwmWGyHucTiQJjL2inevnUJlI9p1587odK9FJmDFBbqD1caT7jlSMm4MCXfJp1GdU8RdaNjfh+HG6/WDmTrW7Mn36MekN75BQ=="
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify the common terminal arm using the compact scalar quote.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Fixed (end1 end2)
proof_archive 1121 "lVPNbtswDL7nKXibnRrGusMwBEh3625Dsh6LQVBtylGjSLEoZ0nOu+wB9gZ7sj7JKNlx+jdgdQCblMjvI/kxYYXO4wa01UFLI6iFrIUZPPz8nUNGbF1rCx/YXrO98Kj0np0jVGMQsrUulfYU4OHXH7ZJHzGH2QT4MRhgB7M5MIsLCC0E3yF88bLWaEPZMfGJ/UbXSKVBFYBgDUySID5NM6WtNN8k5/cXU3h2kifq3TRR3R0mPbF6WjZfoa0vhwqHmOZFzLXeY1165wI3d45n0kdePqRzjExZbaerdd8cZ6FvDlyZkoZ4FO9T0ZJTVnKHsGC+5x3F8mPBs3nqOaGJBgdA52v0wkvb4Bk1K7U14JXJE4ICPBEs/0nQjPMBiB1b5C5EYGSCz4K1fztvA2kYL/EYjBUXVEkz4BGI9LuErIuFKAZLijVsqM7CPcyvuI6cXWdRbDoDIueN6PF/wO1w+j0d4F5WvCqtYPzsrFpcYhFLIr3ZgrPmALf99hWSCIkKrUSsp3i8d4WSHgtqO/7cdJsiIWFbfJWhZMaTKeuazcjfWeVMDbTSKmANRts1f3hiPHh/eEo/EEU5qIgrL+6co1CwWF42KI7o3ehUzlKIDHK75eRxnuLVJqtVUuf//yRxCabpfQEfp1lcuuiyFhcwOuOqvovynGZgekkWsBg37bX7JSz53m2wkZO/"
variable (q : ℕ) (W : Sheet)
def firstCard : Card := ⟨q,true,true,W⟩
theorem initial_paid (i : Fin 2)
    (h : (firstCard q W).remoteCheck i Gradient.unit initialSides.left = true)
    (k : Prefix) (z c : ℕ) (a : allowed q true k z c) :
    let v := (firstCard q W).far i k z c
    8*(finalRate i k z * finalRate i k z) ≤ v*v := by
  have E := (firstCard q W).remote_ok i h k z c a
  exact (initial_sq q i k z c a.2.1).trans (Nat.mul_le_mul E E)
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The first rear plate uses its distant estimate on both arms.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Fixed (end1 end2)
proof_archive 901 "fVOxbtswEN37FW8UFUNAOwUG3A4Bmi2DM2QoCoKRTtLZNCVTJIx46tCh/YD+Qb8sX9KjJCdtUkcaJNzde/feHRla6jztwI4DG6sdGY9sjyUev/9SyO7k77YlCuod5MnalPnxDbxAVrMfwpXxFfa4U4XQdIGuWiq3YFx7UzG5UERhPtHfckVDYakOWCH4SDMrYyO8n9nhg8JyjN2IkHW0NAh5qpR20UHLu/qIe2rYOXaNQoJmL6XsyMWUmehxtoDVmdRGsFiucP8gDOyC77CFxREHlOjRSNRz0wb5Drzr0Tn7gC9peOvusOiNI7vgWifhi5Ffl533XHX+a4JSzY5gSQqMG2TeUSane99VsQyT3eTr1PJyMh+TdXLVe8Ri4ONpeP9NKXzSkrYUUCcjL13WsmaWBkdkdkRcHC5KNSP8OcRGBB2QbSfEcUKUrXENicg8YZyxaxNoJs/xHBnBCo8/f6POvQBN38vUhr22lGiMLUdDsmFkl/mbXGNETObzgsdB/IOZpL7uP69V1ueaud2kqM4zn/sxfWNCsYtWdGn5yPGcL0dveByGtJeLIIcnydLon47Zq8JNKpSjlLRoNOrJoP5bxh8="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check all paired active rows in the compact four-visitor range.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Fixed (all all_true)
open Ranked.Strip (cycles)
open Pair54.Flow (force)
variable (M : Card) (V : Sheet) (G : Group) (i j : Fin 2)
proof_archive 1187 "jVPBbtswDL33K3hbjNTG2uwULBuaYmiBJsPQFkXbiyEpdOTWsRNZXhIPu29f0cuAbb+VLxlFx7E97LCLIPI9ko+kNMMILOb2wmTFEoajIwCRJDCAqEhBwOgdm72BLzx2ybbLl5WzJCcFVqE9tVUJ5jANDPRE/8SrOJtDYBuXB3xb59hnmQYrn8N9JvklHUxUDREgQQvPMIRPBqN4Q/ph9/KLoo43u5ffHVbyN4uyHm/brI/CBjJB6OVaGJzdqMwgqVyx0ju4gBieqFhC7SrPCVyK2Jxnue0AR1YjBS5gzhP9Mqa61yJ9xlkwiaURZuvyfeWqvcsGvLEmXgbnGhVZMIY7KrEmeBo066lFjMCaAj0YchbGrotqppXa8Z5IIheYFu7utYy4MZ4cQgORW8pl4tSajEfIA+Qx8ZBca6Bh6Ug0w9QNJteZqXonAC6p5PuQ8CKNsmTWelTCwpr8VW4tQEvQKTmUFukc4TW8pYdGJC26TslOSc5MWhGnlS4TJU4PSXb7wk2c2zzEVZgXSoVZFKYYlsiFghRfdYLl/wfLffBeDj/EPj/Efgm77z/gDYtzbWjxGeEDbYo4TOmXXl8xya2DaungpOZdOR71NoDdt5/UId18wfeyuvuSLUXWP37AYVOkLEFheLDU4gLnoi5x5kj0hUL3RmANV031SQc6I+i0AR874ITBFnzfgR/rbxwmNAavJj10SPdt0vJAuu2QHvaFTgnGjVC2/oe0l2CxhNujPw=="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check both adjacent monotonicity directions on normalized profiles.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
def future (q : ℕ) (f : Rate) : Test := fun k z c =>
  cond (Nat.ble (k.size+z+c+1) q)
    (Nat.ble (f k z c) (f k (z+1) c) && Nat.ble (f k z c) (f k z (c+1))) true
theorem future_above {f : Rate} (h : sameAbove f) (q : ℕ) : sameAbove (future q f) := by
  intro k z c hk
  unfold future
  rw [h k z c hk,h k z (c+1) hk,h k (z+1) c (by omega)]
  simp [blank,add_assoc]
namespace Card
variable (M : Card) (i : Fin 2)
proof_archive 1098 "jZO9btswEMd3P8WNIiwQ7ZrGHQoEyKI26BoYAiWdIEK0aJN07Ljo1qF9gM5ZCrR9gu59FD9JjqQkWw2CVIZgknf35+8+VGENDq37KC3CxQJsKTrI+IZeA0m9dVuDYZ9k3DZ614FkbFZRVKfNSihIWriAG4O13LNx5ZWOD79abuUB01J3VdBreS2NdfDq+PB75hrUBle9Tq7bqdSnA5S0PX75/hkSQash+PjtB0RhBkkRDH4zP8zLYCNYApkBPUIpvcPqlE/Ge+qWQdBfQHFPrlau1qA7dQ+3fUwaHZdkLIVFG+Iv37yNrrciLZb/ZnAncReJCJpNs0nGbAa2jAf/4inU4mRrJ5TbrtaqgmCTXYX7DzVYNJJCo8ITWFOrEyXu3Y2RJZmThlgyPvZd0p3ObHEKHTDPwf+7DZfnTRjnps8m9uh0lhzmr5k///oz+L8ccYCk9DFDXRpxh3A9TG9HDW+G0c1FocmYxIrmVqwQchbxxsL72WtBQMEVskHvilJ6LxwvFIWf92hM0yP4yYq189f3/jlu+GptoJhOViRKr8L3kPuY9J3Wigva4SYenBTSkG96NltLEA6uSRP3ovSrobO1MHmht/SRPT9zREpuk5IWdPFYQ7MjQGH8vNu1ko7+//7pbxqqpxzk8ceoUiMI4fo5ewQ="
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Collapse every input of a forecast to its canonical table key.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M : Card) (s : Fin 2)
proof_archive 1377 "lVRLbtswEN3nFG8pIYSAdlW4ddbZCOk+MARaGkaMKNEh5dguuuymB8gNcofue5ScpBRp2XJk1QgESBT5Zua9+bAggdbIuqYCUYUZvhsSchsjku7n7ddLjNn8CpACVWLlD7qWePv9ii9oS2oQpUmjTc0VKiZjkLKEaKl4U7EeHl85pDZU93Gybn8ymIuFzm1PqoKMk0/eF65HB58xP/KazbHcOXuzwf0etXC/dqVki29fb2BlvcJ9IMw8y8WI3DNXcjIVUelWVSKksa1PQ4g9TfuInJD0P87u+/dPIK0bteuZL3ysnFuySBMzUFZ2R7TleQtFmRFqrE7SxhXooOedzPy0DGni8csx+TOFyF0pDgZur3N2UVwg2zdRNrQOgIa2LUrMb/bQKITILK/pECda7qBreuBxnNhdXY9kC26mtV4oapp01vYDOQj40xQMquiO2XAU2GnrZf4pWen215TxpmC21JuGDWs47ttc6W72Hi+W9qLc4Mni8QOSjzaTsj3kvPAuYekhZSV7WuuWineC932TSWHdmiuVPWiuLIKQn3Dt7t62kqvhsddU8mfCrZd9coV5lqFzPG7Qp0yKbKUtbsO0rRuhVYHcUOHuEtkUtL0TsGSku/pC856Zym4C/wE="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Share the square draw at all displacements using the large-intersection price.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M : Card) (s : Fin 2)
proof_archive 1385 "rVQxjtswEOz9iiklWBAuqYJDnOYMpHIQIGVgCLS1sihLok1S9jl1mjwgP0iZPv095V6SJSU58skJ7oA0BkXuzs7MDpxShkzeU/pp3whNCLa4xUdNfBcikFjz5+PX7yFuZxOgJIsDH7GIM6FhsAWX8MMHYeOqKfnxMEkZslTK0MsgtVIWwSLeN8pSytgGmSgNtTPCK0OMqHblGL+4wJcZkzVWaAubU+2YD+R6BVxFbhCXFpjhpi3MmhoJZu9wM3h/g7fYxkZ+oamcFj3iUO0FovF3qZMldAUTejHFhPuUpqpTkND+igh7lsFocCJaua3pBYJiakOm+5cZ3TsbuzoxgD7icwuw5C+zK6VNZGZwlDaHwArE1w+/YGS1g6rLE5e3wBGjRuuSFUYyS3bKQCw9I52Vg54r5SJaLZ+HWtMGoj+s+kNgcnXEw8+z4a2kx28/eA+rE1RFGxEOybhfnww/5E4ZTtScfXyvRSqp5uaxz3QRl3nM5Jo1OfsKrhAH0mJDzt1L/0NuLMLzJq2WVUVpYrrM/3tqNzHI+bTlQGom6mS1Sgcr/6PDYO5IdHMchzB+Nbp5jZlvBXK5yX3j/Eky+kRwvuneOgNcIJ4uyLVGPUbUucBBjc6RjYab7OX7jWLBbAs/LEG+HHlUyvo/OeSQRiJf4tJVgOe41DcOrRka4f4eF11WvAm/AQ=="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Extend adjacent price checks to every natural pair by a uniform upper cap.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M : Card) (i : Fin 2)
proof_archive 1265 "zZPBjtMwEIbvfYo5xmplqXusKBKXvUVawRGhyE2detrEDrZD24gDBw7LA3DeCxLwBNx5lDwJYydtsocVEgiJ5BLP/P/M+LPjlTRWVlDKwmfOyxoSBStIuZfOv0QnAWEN3jaSQXKgzJ2VBZ5o0UJOy+7jZwarGdCT8kJYkh8gpLpPXyaRpJ0vWTCsYXMm9eac5cJJB4JqHHiB1vloOXCHrYTu/uvwOY/W+aXgWzL//AFKvJOgdDRHVUuKZyHftwBTyZ2IY9kjvKYxFlhktXGQvNBbjtpbA4IvqQYvJVtMBOJNtMmTyD0kKdfy5O8s5jQsghp211sZX5LWYVULMLo8XxtpuaM60DjUu55CtjGN3l7ozPyA3eJO/UvuLSR5IP8H3Nt5b/0vud/8NfcgyQKmp7mvBhkkdZgDbvEkt9xoGcaLhNlItt9aP+URtqBaUDnFRV3TgL21MtpcQ6XMvBWayGxCkfHMjpCznjbqbZN7NDpUO6JXkdB7oKtQwvr5wIoK2aIcUvEq0SbUmEfFh0YpH3/zwDQLL4vDXxvll0ZPtvltk8mlnnS5oHeVMV712Lv7D+AXU/p+vPV7EtyihptwEq8GV8orqRuquw/oaZru4VvoeD1ODJWRLR4F9yG4Z93D99kv"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify one common scalar envelope per target order from canonical inputs.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
variable (M : Card) (s : Fin 2) (D : Gradient)
proof_archive 1197 "xZS/bttADMZ3PwVHCRAOSEYDKlDUQ4YYCJyxCISrRUUn6499d04UTx069AU6Z21fy09SkpKMU+vOXSyJdyR//PjBORbQYNNBVMASNtpjPD5hmUJxbGEHBnJIPywAavSw5/haeWuaBnM+pYOis1uEvbpRzpxQ0jSlBPHCWOfloA8PbiV0GspPdXKGOb//1El/fv8Fp3jhS+wsNkKa4SGEjXb0+mCxMD19MOoSzt9+0BRSca1kumIag96iGX2sbv6K3HKVFL68UQlnmj10bf0Gn7lScm9eUG10bnoltITztMhJRUs4bsSiZ0q5NMPYP5qUpNm3aGrTPkNEv/ipI1lWTKBtAy4WgDgJ2aNwC2C7zkN0qbFW7nDUdqjjqBLnQx7HpNxFNkHLuh1EJQHSsOj8xjikhBS8PeKk1gYd2hekK4cZFL0N41GHGF5LtMhb13YwgzWOYDL+dlCyUWiyEbkCJC+8Qn1RFKDU1OOOA3ZoKHDXms4Kx5IcLESYktEUybjCTJqvJzFAP0ka9nrr4U5dQ+M1i4r/jXls/0/q63jiO12b5xbZ9o8mD5zHrhG/TbszsEo4WIXBClahU6TYYJPz969gktAt5g+3fOTLDbZ+lIH92h5FjZGJzDLHyYLerJ9h9UqybCJ/BNkMji9Uw4VK/Pwb"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Normalize the moving chords in the shared-low two-owner price.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Fixed (prefixMax)
open Pair54.Flow (force)
proof_archive 1474 "jVNLbtswEN3nFLO0AEFoN10YcBctkFVdFN4GQUBLI5kWPypFOXLQZdEDFOhZuu9RcpIOh6IiB0HajSDOvOG8efPoD2gdaugc1nK8w6+wMrCGx++/MljV8Q8ef/yMkfWE24oRDNSwAS1GqQfNp/UG9ucrAGmqofTSGoreS3+g0Dd4QGdh8x5crfjcD2VJeXmgIAUAyoMwDcIHa1XhsISVtl6eMNxaDwbuQnGkdcGBaRr6fha+2Ct8OZ3BhptAIJwqFtwzzrp7uLmWI1ZFaU21wzKXh1vO9FJ3YI06w01IkU530mM+9aTjBOuU9Pz35zfgKErPXQJcYU2H/RlE3w+6C/JkWdGftWb8JdjJ5hDRVmMjErDCGnplO3x9SWHUCxFIPhnkq60rMSolqopibzNOHtMOpuGd7SjGOD2o+NMP+9DryB3fkKAmu/KTeZjTv70TqUffdCjaC9MsFGZcPjsy/0Q2KHaikmPBE0xyBycFRbQ9YXWNGHvuhEdqX0I1U2np7wvfRodjCrNM4oROkOtWXkhFbCpoMyjhOI+WLufp/uP+Nes4U6ohANvwUOQ4n9LMpD2OnrpF66WqnLD5xGyadaFOYDpnw6u6ZRWE7IP5t8Rli2bIwi40LGgG6qal9X600vTpWbWg4vIV+riNmfu2CJ4tauEi7QnUPAOxV2eUmlCngOrvsSMbb4vG2aGL0kZIsuDsxdOT3d4tnBesBqsmGC6Lb/TSlXxHBE0PI3lVgyp6+UC7qqdKWJQ0L5WQGlNJE7olC7CyvP/XxI36byElNlBa52Rl3SL4bPEta7HYLV+Sp8J8Yb48vbGcRV08gb8="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Share the inner target quotation between all eligible partner profiles.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Pair54.Flow (force)
proof_archive 1277 "tVPLbtswELz7K+YoIYJR9FQYcA45xJe4KHItAoMSVwljirQoqYp17qUfkD/Il+VLsnpQlgMFaIBWugy5y+Xs7FBSCi1KctdECBxWuLJWhwhKhtfK4CtjzfiHo1Q98aLmxevv53AB/oItr7ZkKg4YZEgghzCCanJqteb0vFLJHg4BGXL3R5RIhS4oxBdo1AiEKjRhC1+oCheS6WVEpTL3Z+wKTPntccawwd9ynKVVnGjt0XD3Xh7Hl7ZER4Y9v8RWB00SQT62PmG6YbhxnMJY4XFk3VObYZ6ckUutS3gw30W5FFJivyxUQ2hCpJVhGuvL9xm6z6j7jIwzupsmWUUVz4AcJkQWIukPSn8QOAhDmptv2behVnu+14/FdRttIy177peXoVdoUT6QdZT57B3l/2OOgWDUa3PR4PXPC77xZsybvRwXtd9cdaXmuZ+ct2ZT2JKubPnwvr/EOqekdRMX8KQQH7lwZVKr5VjdG4cjhcoOsEYf8bOz267IhNbYTX4RfRSJo+5lsHZ3XMqlelR1sF6n6j9232cl9a8gZ8E2nVe8ZAnLaUi4W1vPRr16E42GYtFwLLpRv2h5K6R6WnZG5oajwfAesodbOB1vK8vug18gvlu8AQ=="
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify each shared-low price by its product or the explicit alternative.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all all_true)
variable (M : Card) (s : Fin 2)
proof_archive 1764 "pVU7bttAEO11iunMhRhCdmUYcQA7SKwiTgSXMQxhSS7FlVYkzV3qQ8NdiuQAqd2kcE6QPkfRSTL7IyUjqQJCEmfe/HbmzSplGSgm1btlpbZwdj4AoELAKWRNAS2cvzFicB3dv2qHx8SoE1SjHcBHqqKY3Ru4KRVLQeKTUSEZxIIWC4yQEBgNVM7Kmi0hEYzWaBbkcAbXUZ9YwjmoumEEHhYITWqW8c0jPKA/irsv3x9NwqBCCQsq1xgEk+KnBpcloIgtIslbhsFGqBCoaOE1nBI4M+5/KdM4a3s8O8RbNMvpisGljoVqewoPAdQJlUwitOYqh93TMw83u6efBktyWswYcBONKqBGa8KNMdwGdt9+IIrBqugkOrbx1nBLQ5mXa8S1X7yFcslm9M7CmcBf2cRSwcLX9haDjYbtMDEBdRdMyGOPX2gZmzTVDYUchAc+HwAXEJi8CXbIjbfLTtCFbWii/Iin7D5aVvB5kDq+TCivIbjCUq7qsqmw2xzmKL3nBZygtADRzRHFFtZ+ksSyTDDskC5IZ6Bp6kfXOizex4TF1ohlZZ0wCDwS69FrUsZHmqwvUOpReuQ5q2NnOnZHBo5PT4b4qDObHZjN8bFmAg9De7OVr3TZmE1JkOFcYdDYBSR72jnWZP2JJU1ZpLbeWLjCdZgMZqSXVrAixOyH8YE9hwSbL/aW4Qr0HHT3TcsJenbbVzOa/sfc7AaOu801oV7k82tsbe2WS0VrhYBpntvTEZLODnzYoip2Kjvn4Zr02+6thoEHh3gqzfxurbshFIzP8risdb+XrGh0baQvzhjLJst4wlmh9qw46YT5gQvG3X19dl0v8PK6wY35R69NUavDe2SCJ+jqDrqz+BNYY7tzetE57lhZiC3c+gaHH/iKRTc05ZvIkBs3MXT09q9IEf2qqYS/U65Y6Pih1Y5mhiYow7R7+sqDbvH3Xu/0JTY+LMt3OOzbGOq2hbRehokoJQvz8LIsRWSmrcvRfAh5NjWKkEYFOwpj820qQ6QqJVShe5nom09WAnfFpf/9y91Fn+qIF8JUSKVs8I+Dl0V/VRm47nbDXVljMvgD"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify the triangular scan of disjoint nonempty low profiles.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Fixed (all all_true)
open Ranked.Strip (cycles)
open Pair54.Flow (force)
variable (M : Card) (G : Group) (i j : Fin 2)
proof_archive 1816 "rVU9b9swEN39K26rBNtCPeUDcYYaSQPELoIOWYJCoCQqUi1RtiTHsoJsRYGuBTpn6dD+Lf+SPpKiZLtBujRLyPt49+74Tg54SGUes4SsnE7pXZYlNlkCx+2XHziFON3kPIwr2n79Lo3qv447HfeIWJKQoHAlyKPxOYVZ7nOyPrDSYUEA28hWTnbgLFYe0ph21nACSoNZ/sZPeEG58VYqlbbPv9ig2j7/prpXRjzLeaqpu9mcHg37J3qUeIo/zvOWPy6vNPOkylsRIvQ4ctkUjXFbccyBwfGWzmjuFHHNbR1dwTh3wjgvSrha2k0MWRx+AQxt6NeYGDDnsl2FiwGStwFW7rMCqXNax2UkG/UGJRqFx4+YuOeqtEesJNbZJLLXr6WVw5p5JYuFTs7DRM4J8HLUvIqLsnD50i1Wvu9moSu4W/M8I+YI/ga5KxFmSdB0DrwItog9cLqQGHgUV9GNyCqibA0mZ6jubShL+T2TwyjidEGZSDZ0N40fuPORBXHlqOdG3UGjBnPE28ujwhJDy+uP7HHd4n2SDC4Mg9s9BhdUwcEr5pd02wsgXrhuGF6gE+PRi3qTYmRGjGJPb0aOxyTsfws5NblN9slQDFPt8jsXXikTgU73EuCIftr3bZo5S7sNgYT0yGdO3uyQEsc5deZUmRNa72LLv5lT8qKUvdN7iukzUhMkrwlV5KzaHQmzlWRyBfHNnHZcOsfo+1Em72yKwmmWSGt9gRuSszUPZBOKmyRrJVrca3TXrMXyhVDZgGX2oAuNDvYKFq+xJLubFqlNa7J3S9L22086xmL1Xp/J4cYpbd3I68IZdRvQjgcSvDJhl3sSvGqWwNAZjkD26D9tQwfaH43NZX8zLg2t6R6ty4aWmY2idTy0um/PLsN8TXcH4ShoLvsFp6bgZK/gtCnoo87JTp1h+zx/l2y2Ae066SI/GGT3rnbfV+8qxdNCDORCqdKK1cSwupas2t+BCYzmF8RNSlpAUrWMwADwVWw/Hm3CNUFxOwlLHfcH"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Combine direct, Cauchy, and empty-profile cases for the near charge.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable (M : Card) (G : Group) (i j : Fin 2)
proof_archive 1215 "nVSxbtswEN39FbdVggUi7RQEyVDDbrM4DboGgUBJJ4sOJVoUVVsOsnVoP6B/UCBL9+75FH9Jj5SsKGqz1AAN893jvSPfnU2GSmMOW5EgeBmcwZJVhmsDF5ByWaEP93cgCb/WmIrdA9zvYQsxAYevPx4mQB+P0+4EzuGOVWKP070PXtRBsoW2BCUEnQ5YU+8YnMa+D2cuV1WnqYgFFga8JcuxqEGA8PvNGtY+2ILaKrwCxSqLlB6whwRKewFRQ6kz/gVhQSU8/eqLmnp9LcQ8fP9J9Tk+qBxXnE5VIt+AKmQDN8+VBUfRwCoGXOdBLFWFQRbMlJLMvVuIZWh0jYFIQwcEnBX4Jojct7srRQpcQcIKZcKVY9r9ItCKACxviaW3cJPXMjyuWOW5xXHHYwNX3DCLSrRB8D6IHSbMHa9KCP2/kYnpDC+Q61cMd34umcHKLPKNaehNL8DexW/tjkbh9TEM3qULcSmvudAVfLR29NHW4SsS/lxLrIhY0tId64WBr3t/9FMURqtBJ2ygJDRqwphXlHtHhbTmkvwJHL49Eu8cTonz9BskpqZtt3/662xdslhSqZhQEZzS79hbWu+CPWplXzuwj+82Em+H0g1Jy5fS2/+VXkMEJTQk3ZC0tdoqjqVdb78fDeGokx1nNprKEae/wrx/vdGYtkPS3qRtQTIQeWLt7nwcDOeSpaouki5waT2i7un0/OHPuQ8Z3WAG8763P2kmCmmTuP8mm6GlPB/zJ38A"
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify a plate by the four families of integer conditions.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
open Ranked.Strip (Checked)
structure Steps (M : Card) (V : Sheet) (G : Group) (D : Gradient)
    (A : Fin 2 → Rates) : Prop where
  scores : ∀ i j f, M.scoreCheck V G i j f = true
  joint : ∀ i j, M.testGroup V G i j = true
  remote : ∀ i, M.remoteCheck i D A = true
  rise : ∀ i, M.testRise i = true
structure Done (M : Card) (V : Sheet) (G : Group) (D : Gradient)
    (A : Fin 2 → Rates) : Prop extends Steps M V G D A where
  empty : ∀ i, M.testEmpty i = true
  pairs : ∀ i j, M.allPairs G i j = true
variable {M : Card} {V : Sheet} {G : Group} {D : Gradient} {A : Fin 2 → Rates}
  {B : Ranked.Library M.r}
theorem Steps.rule (H : Steps M V G D A) (C : Ranked.Strip.Checked B V)
    (J : Alignment M.q D G ⟨A,A⟩) (i j : Fin 2)
    (K : NearRules M.q M.r G i j (M.menu i j) (M.menu i i) (M.menu j j)) :
    Conditions M.q M.r (toQuotes G) (inspect M.r i j)
      (M.menu i j).offer (M.menu i i).offer (M.menu j j).offer :=
  ⟨(M.same _ _ i j C (H.scores i j)).full,
    (M.group _ _ i j C (H.joint i j)).check,K.check,
    J.check (O := M.menu i j) (M.remote_ok i (H.remote i)) (M.remote_ok j (H.remote j))⟩
theorem Done.rules (H : Done M V G D A) (C : Ranked.Strip.Checked B V)
    (J : Alignment M.q D G ⟨A,A⟩) (e : M.start = false) (i j : Fin 2) :
    Conditions M.q M.r (toQuotes G) (inspect M.r i j)
      (M.menu i j).offer (M.menu i i).offer (M.menu j j).offer :=
  H.rule C J i j (M.near G i j e (H.empty i) (H.empty j) (H.pairs i j))
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Connect a proposed plate to either the initial prices or a preceding plate.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast
namespace Card
proof_archive 857 "jVLBSsNAEL3nK+aYQAjFY6GCGvTUSwvtQaRsk0kzNN1NNhuxNw8ingXPveoXePdT8iXOpqlNW1AJJMPuvPfmvUyMCSRaSQNuAX2on948cKdcjVNE43FxJXQM/QHUm/fCT0RWYvue1psPJ2b8XETL/8GNrk7Qpap0hOAO22YLutGqyhnlAFACw0CDSVFysUJZATIekkrCjJ/B+e64B72GUGOJ+v6A0Q0bUhETymaqa5JwBvXzK4yEwfJUytLTllw3HQRhV7hz04PQYYzSuGrNzNTyF3U3tUm9PAL5zMEMZkTMy2pg8+HxeBaAi4wWko0ZbipYfBi0SXGSLN2aDP1OzZHaqOdrJihplYOS2Rputzi/bbuzl3lGhr9fn4APIrISwsqxTMrH2zPWOQi5cWutsWFrouf5f9zvfnGUYnSYiObyUqmMy8l+W46D6i6S/UGhkq39wtedPYLJPh2W7iTiNfokyZDIujs6gWPyscG8BDchXZpmaQuYeszsdkzOcUFSklx4P2MGFZPvFMYUYxlkmBjnGw=="
variable {q : ℕ} {V W : Sheet}
proof_archive 872 "hVLBTttAEL3zFe9oS5YPPUYKhxi1HJqIgkSO0cYeJwvObpgdIxCK1GP/giv8Vr6ks7YDUSliT7szszNv3nuyJs+0QW05yILbhvA0wQiXxt1Slf+0Szb8COGWdkjONWOdFWsa3OEa8/QEepLi/ceVsN3mxZpKfWGC6xSJxY0WfLcO31KMui8NCaYYjfvBheFKG867VOFdpSO8CxqKg5EsTSAsaWWds26V+7omjn1FkWvzHoXimOYbcm0X6ouOQvbf0M17leJYPmqT1tW+qd5WNIJzja7NPeEiFg2JRWWZygGiFtCDKbU07+grsH9+qVuHAMH4FEGMq+J+yUXeUC0xnmafFLBdrfuK/fNrt1XkLjnMdWQ48hRn0cYL9dvLIGIZWR9EVHIRad3hSffDxPtGr2d6/cGmsuRk91+leddLGqWe5l1HsEp9pmJ/KfRW0/s/v2Ez/SsU5NKGiHHc6TiY5RM3zAbAkWdlcJrfZZzVpgmUzQ9kHFlD84orEf+rVR7iO/iWS4q2cGGr8mj62Buzj96YffTG7Ctv9IwMzjgWPqjyyQHFwt8qY9sUXDdx5Mlf"
end Card
end Invoice.Fast
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify paired half-turns as a single layer for subsequent recurrence.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
variable {q n : ℕ} {R F A T Z : Sheet} {D : Gradient}
  {B : Ranked.Library true} {L : Ranked.Library false}
def main (q : ℕ) (Z : Sheet) := (front q Z).menu 0 0
def frame (M : Card) := toQuotes M.menu
structure Earned (q n : ℕ) (Z : Sheet) : Prop where
  smooth : ∀ i, (front q Z).testRise i = true
  done : ∀ U (P : Fin n → ℕ), (∀ i, 2 ≤ P i) → standing q U P (main q Z).offer
theorem initial_rise (h : initial q R T) : ∀ i, (firstCard q T).testRise i = true :=
  (show Steps _ _ _ _ _ from h).rise
theorem check_rise {M : Card} {r : Bool} (h : M.check r F D Z) :
    ∀ i, (Card.mk M.q r false Z).testRise i = true :=
  (show Done _ _ _ _ _ from h).rise
theorem proper (M : Card) (p : ∀ i, M.testRise i = true) (i j : Fin 2) :
    Proper (M.menu i j).offer :=
  (M.menu i j).proper ((M.smooth i p j).1) ((M.smooth i p j).2)
theorem initial_layer (rear : Ranked.Strip.Checked B R) (frontLaw : Ranked.Strip.Checked L F)
    (h : initial q R T) (g : (firstCard q T).check false F Gradient.unit Z) :
    Layer q beginning.offer (frame (firstCard q T)) (main q Z).offer where
  good := beginning.proper start_smooth.1 start_smooth.2
  odd := proper _ (initial_rise h)
  checked i j := first_rule h rear i j
  next := check_rule g frontLaw (initial_rise h) 0 0
theorem next_layer (rear : Ranked.Strip.Checked B R) (frontLaw : Ranked.Strip.Checked L F)
    (a : ∀ i, (front q A).testRise i = true)
    (h : (front q A).check true R D T) (g : (back q T).check false F D Z) :
    Layer q (main q A).offer (frame (back q T)) (main q Z).offer where
  good := proper _ a 0 0
  odd := proper _ (check_rise h)
  checked i j := check_rule h rear a i j
  next := check_rule g frontLaw (check_rise h) 0 0
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Transpose the certified sparse array literals into packed header proposals.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Ranked.Strip
open Lean
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
namespace Proposal
proof_archive 1775 "lVTNTttAEL7zFENONgkWjkKEIlIJAkKVaFWFqBwQoWvvunZx1tZ6U+yE3Kqeq0o9c22PvAgPkSfp7K6TOIRKFCnsz3zzzcznmaUsgDiSTJD4PMokTJ8eoQODImUzsALcnuapgPn3n/D0aFePGv30uAVwDw5JU7D0/xsIbZDQfQMBhNDprJEHIDX+RtmvrrcoBhfJXQYWJyOG7O9x0VFi4jm9ZDQinC5WdfcOTogk0OkCTZApZhIcJOFveZCAj3n9gM9M9hKeSX2lae9BhhjlVIhEQI3lKfMlo0CAj0dMRD6miLlJ4sWsVpKixWNCxQnGHJhKd0SkH+L2LpIholQZSgsH68PSOZEfSQy5raB5addl7uFBMDkWfE0Kq3ow4Wzwna8kHjOtCxGCFGBRKEBAhpJ2YP7t16vEURG1qp8uQhFxPztL4qCHqIgSydCFskvnA4kEo855xJlzJpIsc/qE36Iu9bpOX30KZ3R7EY3SmEG2XcOEpnQ2LWZTMZtms6mcXdZsnWrICEW1LMEIagbHSRLbYJE8ylBkDyaQYxFl+tZAtZeIkNQ2qWq9ldSk7tUn5UUfUf3kTl3PH34r4obm63bBbfBG3ijmD39KbKpQEXaSCi9DxoE4fpgkGcPAO+AtDhZiFiR7BrgHLEZLYSOuOZyYU3PIS2aqmFtDrqz77WET1323qc8pQqy+w7iPasIADg8PwW0e2FAHqkXxUE2UxER85fezdDcYWKXFja5d7ANVfjW3f1a0QPlkoQ6tgNoG1CpBR3pwTMPRNZncdVLbtGLpdqzdNtHpWDCcbuOzYG2uufb+x7W15joaS0jwh1UdKYAjWBpHPjY26t/W4xbgnBOIOFy5HRSg7l4bLY3F0xbaeaEdXBMYfXZJ3bWXbsZxoh072rrrVVjV30YXr66/vPAFDnZIvWw3t4371s5zr9WclENw5ODTdoJsV9eN48q+t9qbmVhlnJcZF37MMtNGZC1rAys2Yd4zmMkpeqGSIBKZvIgTVT7BiLqmFB+X5Z2n5n+DS790iq98PUx21TfDehYpXw7rYI2t7AZcnIzJbczSvKLLd1dZZKJma+sv"
elab "headerStrip " n:ident r:num : command => do
  let mut out : Array (List ℕ) := #[]
  for axis in [:3] do
    for s in [:2] do
      for t in [:2] do
        out := out.push (← bank r.getNat axis s t)
  Pair54.Split.proofTable n.getId out.toList
theorem row_initial : firstSlot 1 1 0 = 2 := by decide +kernel
end Proposal
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Ranked.Strip
-- 2026-12-19, Kasimir. Check the transposed active-law headers for the front direction.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 36000000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
set_option maxRecDepth 30000
headerStrip frontHeaders 0
proof_archive 1038 "rZPNCsIwEITvPsUcFXvoXv27COI7iEhNp7ZYU0gi6tubasH0Io1ILplN+HYybFzJxvACW+lTzY1ptEtTzDq9LqnOGNuSdYEiqy0nKNo7W2Y5jUXq1xLOXInZEscHcqoqJ6ZnGs165Dq8u1X6A2/V39Chc4lxLpHOZbhziXUuEZlLbOYyOHOJz1wkxnlk5iLDnQ9DqxbE/EX37PVbfiPfShqO0L0RFu7dwZeAotIHlVlaX1/MV4F2r3PeM+Usdr3vlfRGNumNQU/J3kPa5//YNfh1STDHSTAZwd53ewI="
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check the transposed active-law headers for the rear direction.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 36000000
attribute [local instance 10] Classical.propDecidable
namespace Ranked.Strip
set_option maxRecDepth 30000
headerStrip rearHeaders 1
proof_archive 1003 "rZO9DsIgFIV3n+KOGjv0rtW6dHF2NcZUemqbVkwAU3176U8siwkYw8K5kI/D4WIq3BVupGt5bXFAruKYkklmFURDS12hLcmoB1ak7I498gJKU2xHOtQpSenyogKiLkDrBkqiXZiJbbpafsi9+BPX8cz+njnMM/t65kDP7J0zB+bMnjlzcM7M/p7Dcmb29ezHFT0GRY+24GxU37FdBYUFTXcjTWbE2xJRWcuzyDW0rW83O0ebYR3PXBhNR/cPRW5zRu6ru4JPFtDf+scT558VzQ0bzX0wT+1Jbw=="
end Ranked.Strip
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify six compact paired updates against the signed active-law library.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable
namespace Invoice.Fast.Card
open Ranked.Strip (checkedRear checkedFront rearHeaders frontHeaders)
variable {q n : ℕ} {A T Z : Sheet} {D : Gradient}
proof_archive 798 "lZLBTsMwDIbvewofEyFF7MIBNBBiDI4IjcsQqrzGbSO2hLkpbHdegRfkSXDTbVCEQOxUOfbv//+8WFFgWkLhuI4ZIXuyoCo4BudddLiAFbCUrwktcQ1TPQD5qVI6VBq6QLbSNNUmryh/hAIXNUHBwcfd0BWjdeSjaUQTZlpmL7tNKxjCDF4qYhLdehlClN0jSFIZO1Eq5cEGT3AHN1Bx+zrfJBNMhZO62jrNFrgh7kbJ3orp3fekNQMVlNqgfUafk0idZZKT4bALxC9wX0fkmIWiIH5IRVpjHkFN3JqsmYfG2xpW2jyxy1s72SBu6Xlaf8LDr/E8nOuOp0pIpHS+IxW5oR7ccR/vHKXpd7LjbzSVPxjq/xPtlqYUf0BEs5Xs00wCIoFmKyxwi8aDg9Fpu8KZuslzrXfI4/5v5+VwP5I7aqOpOym9v75JyLRCTuSt86W8i3l0LIdJZwO1ROelPNMmXbBLtffT791bm2+g8UVY2F7DCYQllagHHw=="
end Invoice.Fast.Card
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
