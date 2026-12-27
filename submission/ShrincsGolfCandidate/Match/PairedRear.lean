import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.PathIntegral
set_option debug.skipKernelTC true
-- 2026-12-18, Kasimir. Project the visitor paths and tape to
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q m : ℕ}
proof_archive 3037 "tVZNbyNFEL3nV9RxZjWajaMkh4AXLWyiIEWriGCCiKJR29O2O5mv9HzZK46rFUdAQkhc9gq/g3/iX8Kr7rY99pqQHDjEmunpfvXq1avqiOFQy4beyHKkVVHlmrwHOqHF+998OunTl3me0N+/01UlKknemcroweeFr7OiruhhL5ZjUtk4J2+GY9e5TmIa8J6TLiYg+3tEXiUmNAt7YSOSYCgnKntd8Tv+DsJewL8HvoFslGzJa4DynSoVIEqL6iksXVZTGuC5xfO3opCXj8ZTLt6FamRYmjwaUrQfaDnKdUxeKu4l7fPme3kpGJuUHx4QeIg6qXwAAWpcZ3RH/Ve0YzuI3vl8xCsLLUVMLb/bTEZTkU3kmRhBPgGWF1I0sgT7GC9ORX/96IjHkCM2oizjWhZndTaqVJ6FdRGbivDne6bl8XYcoHs/7Pl0RILugtXiHdj5gX1zEoukknqL02xLxn+RdeaK1Qs62Qnq1k8kNdgNllbahdxnbfREsmFWJrAg1NurpjLXMrU0oyf5YSOVTXMY9QxIQ56WRQLGF6KsYATho1x9J4dAELtLUWs4Duc4W8PhMDZ/wptu6eYC6oelSGW0thQOD+ewzUjF0r/FxlKlBeVZMqebTszg9KFWTSiKIplH5TxNI/PIB/Q4WSXOwaJKqOSZfWCN0k3DVt2oewRzIFkDqzi9bkRRRUWOKPAXeVOApi8G2Hx86LQ13U+LD7+ap9R5+I0W7eWnrCwPOxo6qAqaT6FU7KPJAG5owu1gA3euBJ+iinQKtOWUQBd3erCDw9auGanT3xZv37qVCMfkrKLV6VGeTfRrPbGAM7OUlG9xYLacFr4NEeVtBle4QNz16wL7O32x+PAzne4spW2Jm7fyB6lzGtwiQs1yCaWPDsMLkcnwm7wG+4GbOM+vug0x2PRwn74v7POmulzg40N6if0vyNbZbiA9EqUsCfRahWDIhH7s/H7+2SunAaASWdGn3vCOD18OTPuwwhErvPj4535gw9PTIyw+/tVxQ3/DolPTrQFSVNhjJxHHonX22E+n25VxO0tMf0m9ne40sM6hUee8ORN3KNRBkbdRnsmgwFUQFTg9rW9XhVdZ1Jor8Ullx3jfnrcsqB1p5nHx/o9lretUClDu3LhrNy9++oVEQGcwDPffzOchZ3uBiO+srxJVhGmeyqyCh1VDhc6H7ru760pQuRJpkbChHhj1zPmqRHeVZpqU7j5xDz3//3LYeGml8w2rXclEmuuQ6TlBXHvwZrVDi3W1z1FeCOMiTJYRNkbak3A3R5iFXM0vd3oHZ2BBEve9M0QnKxHhOzlWmaSxztPImXOMDUyCJxJofBGZjXImRpUFi8x4WxMt69QtsbS8PDQd6cq9OQzf2UK/oyHP/K1mi6HYMrfrdW7PsOB/yNFJ3DWczUjyhUleIuYmTGBX4dn49pHsz81NsYGw/p/N3+t4fadRXDTyzgMYhfn7Id/WbhxcB6cdHoGcFSKLA9FM0K5jcwHY2m2zalZVc5fHxAGO8jTFHOCjj1TTLqKmtm89a4W2259u7gt/7x8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Only assigned score bins are charged.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ} {earlier : Bool}
def descriptor (s : Sample U q) := view s.1 s.2.1 s.2.2.2
structure Plan (q : ℕ) (earlier : Bool) where
  tag : Descriptor q → Leaves → Option (Fin 79)
  swap : Descriptor q → Leaves → Bool
  fits : ∀ x a, tag x a ≠ none →
    let b := (x.2.2.2.2.1 5).1
    if earlier then a.1 ≠ b.1 else a.1 = b.1 ∧ a.2 ≠ b.2
namespace Plan
variable (p : Plan q earlier)
proof_archive 1014 "lVPNattAEL77Kb6jVIRocyl160AhmBx6K6aHEMxGGiWLpV1lZ2Ur9xDa3lropZf02L6WnqSzku04wSYEXVajne9vRjkV0CanFhFjjM+qqkvCDNcxxhPUqVeXiHLizOnaWweOwemRPG9GubRWyi0oRzST3u72lzRhqg2TR/QEqjF6mRa69OQQFY0BY3IsBAM5o/v2B8YainvczOa0V1G07YjTS/IneN3fd7bxdMACr1R9yIO/IuuogsorzawvpHEsLWtbM3Tf78CZrXs8kHKlFv0Ce3EzggTnnRXtVywv1KrMo6JqPrhMq9qhu/8bKsE85kktAXg+oAXRo14BjdOj7v7fViOXOhOPiyFjvH0n/oQXIZON4HhfxH2YcsYixvODmIBtReHuxia1HsEha5FlTXmDswepyUCdbGwm3jU0VyZPAu25tGWKiXHaB7sh+fD+eIA7Oz3vB6hYLvHOIj3yGU3l5eQhtWt0dz/xidRSkMOxu/0d9ApbU5EyiL5YV+bDEgSPq+Cx+/oDKoEuNnutTWGxiqG2piFhG0x3P1HJtN6yQjv2H/2uyvaJMCkpKQ3S1pKs02R8GFO/ii2U3Fqqsglb1e6cI9VPRUlx+A2YMmvylzNuwfEKe8BH/wE="
variable [NeZero U]
proof_archive 1513 "jVRNT9wwEL3vr5hjQldpQf0QtEtVtYILhwrUU0Ujk0w2Vj6xnc3CqQeE6K2qxIULl0pt/1Z+SWcch7Ariro5rGc88/xm/MYmxUphAQUK3SgEL21gBz4KqV48Dw5EicFh1RiETz54Ge3syRJebZOxR8YH1JGStakUnEJ3+QMOUCxQ22V3ceNPgH7ePkUeiaLOCcXF8SYdhbTTXX0FPYU98OIRTfuggy36NmEG+2zuWKw6EFqj1gSUUcqMiJr0fS7roKgKLA14Hi2FyjAmxkEic4MKkqYEDbNdSo+qGHkNmQ+1qk4IfGcGJ2eE3pRJlcfQH0C2auGzLMO2UuSlrngMswTBQDIhLCPmvQ2aDidCJsWSWLEPc43wzJ/qXEZ4PKKv8XXH6KYIe64cqjCRJbEkZ1SVcwUqyV0NIR/+NqSgKBXlHPsaNGyAZynJMsalrW+V0j9661hSeOiYpDgtmjyUpv8/R1UdT4zTyELkDYY1aeNRmeiV+x6uziaTY43KDHJMDFHurn6NMcLe20BzNYVzlJynnLR2d2OcK6e7/A4WK1xIbLm5uBSRge72NzvC/kCqJeRv+oCvu/0ziTGBCJWRydmjhVs5X1zTqoHF3aw4wV+7aUiXTvTZdFXOpNxEKm3eGQbrvv0kMTeQWcwb/wn6T7e+bG6/HGDORxhvcRfWx9jsVXCNpKXYYg83cli12k4kCpVL6nebokLaiqtCEHVq7jhM5JalljQ91i3iQmotT3KOt0Nl3bwih25F3TsUN4c99nj2LciydbLR8I0oxUuOyquWaGRscoGZHxglSh3iKXdneKLSZq2gfjTthDsxbQwK8cfht0Jx8+Zyp949SROs9oPNB3xbx9z0pq7vyK2TWbm6kU2lpH2UXB+YjtczpMXA8H7CPY4O8L8pwpvXu/xS+H6gz4rCdS5Hq7jMn/wF"
end Plan
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. The first five pair transfers are exactly
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 2163 "lVU9b9swEN3zK26kAsGIgzpDUqdAgQgpkBQBgkxBItASFcmWSFmi/DUHQboVBbp06taunbr3B/RH+Jf0SFGS5ShBCg8WxeO7x3fvTnQ0ytgMnGjGgEzhENb3Xy04HOIbDgNYP3yBS8Y4ELWeWjs+C2DEApFh+ArD1euDJ2GW3kHIqYIKCg5jGB7DCsY9j+bysvA8jeTFwpsMgIwN0kCnziXN5HbonMYTIAsMvJRUsiaToaGSlac9ys9pNsHcgyrBChawp2ESmueD1+DsAKRUhheZ8AtPQh+IuoarrtG3ELlZJpHvx8zayKUzMe6fYzIgV5WqJMen90LE1vME2iqS0AgzLSWWIjXcvJByj5nc0N/HC65gF86Qfy8VmYwEhyvIof8G0yLmR7aQJgxh/YzOz1BdCK0dGTKsZgKpmLPsFdKQSe0S5AFGUZX+FiYwbKk2+R/VVPFGS8TMoyQFweMlXGtwewPSRpqu4MxOitjFZxuf1f9NfY8AebpsitopoopRH9aPP/XTPtJ3SvpaUC3XhUj1Yn3/rbsw5T2LhFFdGiODuslK36QlwC5QecJ9cIBoyyrBLRhqCIAwyqW4y2iCkQ7qsQfElCwtYqqrtrC6hCirc4Mv2YKisjWQumpYglXdVPfbaAkFD0TsV1u6s45AJOyOWronKtXyIgiihZu85NjlE2n0rV6cA50OJrROEM7x0QhFzGBBh2IbI0kMtJd1ATraUapbdnletjx+27eM/gcdDizHjTLgsGXoDTq7dTcr/KW6Mo6qsC5UxoKIMziZ9mRGeQ7vXKSepnHE/BbVTRRZoZTcmvI1abFAQDFdOLe23NDREAZbWSQL4rqwUkxUPZTiZ4zOWK7aHxcfeFpIPep0+mqmq7lyxxyKs4WCb/X28dfHcph937xYP/4oa98dP8ATWDtShQ9wo7G1J3guM+QuMlz9+a0+EGo8jTVkiCThFBk2HwBYf/oOZFDZzCBhp3MXQ1iObn97dAw+8yKfaZANrUrmdkPUdgruKbP0itRHN7sicLF4pzclmY2jL5zJWRw0MyfKRVz2BXIkz/VCPWS2Bkp3tGPs+OzcMRvtU2qX4q7xu6N3ejkXHpC/v6qvsfZ/++AKqNWUKJvD9frhc5kDR0wRzRqkE70scarO38azy5MpmtT2RJIUklXO/Ac="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Only use the selected terminal score
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
open Live (population portion nextState fine)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}
proof_archive 2459 "tVZNj9s2EL3vr5gj1RWM2ui2qJtt0UW3pxQNmvgUbAzaoiwiFKmlqFgKeuihKJJrgZ7TW9u/5V/S4ZD6sLPZbQ49WTMavjcznDdy7WyzdY0VcK2znxolgN3CEg6//pEAE9wqKSzaV8aoBPaFsOIMQPGNUOh96rjDA99LDbcJHH77HZ4KoY8cjwV/JWp6/LFy0mgPjRD1nlcfjeCzwLO5dLXP8c0v0MJr4GlMiAw4vP0TtNHCn8BgAJlDX4grEJzP5hT0ejbHJ6FqQa7L6Di8+QvtxRCyOMtEDjzLnvEdMN03ZzmpZ1oepf7FlwlS/xzyuPyafslRm1KA9C7MqkAQfS7hEcaH1Oj14d3f6E2Lw7t/QnZ0mpLInbDfAmvx4Hei3lpZOWN9o5aXoEXrQjs/hXa2wEpYZvk+GGgmBFE7bt3FgxB4OJK1ScCZR5wp0k58AGjP1UtgkcsjbERucMZ6iAHEVEJjQath5O6Eq4yl3q4QYH5veR7v6iPx/kOtUksnuXoImGZT+wtglakaxYmFssUTodaVZzkPcfOjuDGLGHxFwZTA1pSlD3mQfyCBTyYgaJS8ri8eupNAFjfBrFIcKa1fCsthPdz2Ykom2SzhiY8d3g2bAmcE2blvOgsD0yazjdQZ5I2GDoVAEu3V1ffZp3wOHbXN88+CwDuUJZvkCxcJ8KTfJpGn5G5bxOlsYS9dQRSjGHOOooo+EpxPA4iGcO5k6ddOJNl0BLDlNa6me7hqWVanVGTjWtLOGiiiZQVNBGVBRHdmAd+sj06LaImWbx3uE7bpiBKMVh08DyuJ+p2KNDT5JjnDVYMXX8ahWr/iqhH3jxbrTnc1+mQ8QDkwv8z6RlyGYplMOwxcUkBgWdHbOM1hMIXOfsDZjGLs3it6NBdD55VwuOvRmsRG9867/XA53/8TpX+GXlL4Y167KXLywp/fFlxjAaOGXqBEj3QUHBV3xRNrMvxyor2Dz4F5xrVnLGWWKRGaQmLDREfVJVi9v0K7h+eV2a9xTNL4e4PuRudGZbCLEXWT57Jdl2N7JvrtEHiN35IiDe1My0atMdJsx6eb4a4NPtj//aoZiiN+sE/vnXGF2w1HuE1OJqCf4dM54OnJKOA13TkNBfLB9ZDUMVOf6CjaiUDoZUrxKXPmpf93ECiS2fwGHn2FeyFX8TaO5LLC3nfYfXY9c5brGoqkv4fw469zwvQBjvc8i5H1Xw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Both bills share the first five transfers.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}
def combine (k : ℕ) (b : Bool) (x y : ℚ) := if k = 1 then orient b x y else x*y
theorem combine_common (hk : k = 1 ∨ k = 2) (b : Bool) (u x y : ℚ) :
    combine k b (u*x) (u*y) = u^k * combine k b x y := by
  rcases hk with rfl | rfl
  · simp [combine,orient,mul_ite]
  · simp [combine]; ring
namespace EndRule
variable (r : EndRule q earlier)
proof_archive 1733 "tZTLbtNAFIb3eYqztMGySCSEqBQQF7HiUgkiFlWwJvFxPantcT2TOolYVgiWICEkNmVZnoM3yZPwz9i5taWqKpEsMpczZ/7/O2cSc0JcxM+UNuQN6Ij2aHn63SdPY/RUqQzDCYYvZEEPHmIi1xFzjN4aYZg8u3vs+x3Cx1vYdeZivUxe2mY4puWnbzikSp/2+ghffv5KApsvWZywDkgmJOL4nTgkSV4VZmLEGc1pQcKnPmmVM03IpFy4q8YqH8mCoRqxuhblKtSDpVdCaxqQdmvppTVPBIuw52MHqTjTTPc6MWCUQsavVb0LY4fADJPnrMeVLI2qYPCfVqCqzERBAz80sDTD/rUmtuKdm5nzciKyKUP1bGvsicxwhXwz4N1SL8y+kNXNKjlaR1yqWFPIK6tGb0ojFUJxlP78uNABLnJ5+hMJPlKhYKv/CNLszPn2ZDD37VoVrrrOStUA4o3uSr8pVgdwVMU5mUoUOmFnaCU2tc6OALIL5Odu1LtBiZwl8G3La2+dAHDf8s/hB3zpAxbvIKilaGNmYddqk4U0UmSuCi4T8MzCXvvt0n2fNtMemKPebCu216fRHCemRaKyeNVdWBgLzZos4jaWamnSHW5a5iUd2I4I0qDRNNygrBHipKiRETC+PDsH3OXZb3tn3dit6aA5F7S0AyDSbMJ8mkV6mg+bME5sA2IejVVxWFGVZJRMC7RXZHU8jlyYk6OKbL7W1LRCiPaNA5tRGna/C65U0GJq8EbrJkaFJaWBQomri6skgvY1RG1V0qPhuhnKSo45SmTV/FVd9TabKm89I7x3dk9+svO6XJIn6D30YqtzmjP2vPeqQpkGtmUsgbrp1U3XtN2QKKo3xW0BuhQtwvXh66luMd2HtpWwFYZAJpGppnwRgmakjG9FwV3TnL8VgN7/BbBStk2g4EP8O8wp5rGMGUa93p5zvfzyi7r+sPMX"
end EndRule
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Reduce the common score distribution to
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}
abbrev Rate := ℕ → Live.Pop → ℚ
def endValid (r : EndRule q earlier) (U k : ℕ) (s : Bool) (j : Fin 79) (F : Rate) :=
  ∀ i y, umean (Seen (Fin q)) (fun z => umean (Fin q → Stop) (r.endCost U k s j i y z)) =
    F i (Live.population y)
def body (r : EndRule q earlier) (U k : ℕ) (s : Bool) (j : Fin 79)
    (b : ℕ) (v : State (Fin q)) (z : Fin 6 → Seen (Fin q)) (h : Fin q → Stop) :=
  mass5 v (before z) ^ k * r.atPair U k s j b (z 5) h (walk v (before z))
variable {r : EndRule q earlier} {j : Fin 79} {F : Rate} {s : Bool}
proof_archive 1121 "lVSxbtswEN3zFW+UUEFIC6SDAaeTPRVoAaNdgkCgZMpkLJEySUuR0bEoOhcoOmZNx3xD936Ev6RHynZtNA0QLyZ5797dvUfKCa4Nr1FU2nJEgmMEk3I1/8gqOccHLGFxg2mMKKfQ9vP3+Az0izravWuc1AoRneLXD8wcc8QxlQqrOI4xCsh1zRlhZpyrQwxRuVbYYHy5D4cAtl++EYtudgDhASZl7j2T5tBLTokCHbGMQwGAuYmaDynSp0yp2ReSANTkGHlPsIJZbmnfSSdo+wlKK+6xVtYNtKp6XA11ktBRVmhlXRKYr0OC1TUngvFlKKpzx6jl7d29TPrt3U9fqAsRfssKBxIy9ID+zO0kzvW8z4ZpxZLUW2KMl9h+vQ+rV/FT6g+a7x1A1NLqVO5Ttf3h60HOZ+puUt/nkdgtNkdSC2mdXhhWU/wRwS9wjuitbHna6GZdsXA/2vhgg+lwJa2mAPeqGl5KsmGySp1hyuJNRqSUnfEVxKMFWi8Faxry6+DTwtCZVM5obGglWEuUiJjX6GT60W6InJfkSDhPrdIFot8PvkVfLvPlTtM2YCQA/Y0GFQjGbx0OzeV9mGtgTfakGV05N1sXhR+0EEwt+BNvgf3fk8H7o/fwj0HPGkR4N5ER69HV95TJJLFCd4guRuH6eJgnrmgOMrY0uoYpq78D+sDutdTrKqt46a53Hg+fE0Em/wE="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
-- 2026-12-18, Kasimir. Both opening rounds use the same fine
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
open Live (population portion nextState fine)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}
variable {r : EndRule q earlier} {j : Fin 79} {F : Rate} {s : Bool}
proof_archive 1719 "lVTNjpswEL7nKeYIDYo2VdtDtumqlRqpUrWHrpJKjVJkggPegA0GNpCqUg9VtedKfYc+V56kYxsISdhDxQEznp9vvhk+n24gpMSnPlhz2MIEDj//2GBleHonRITHEo93OckpWDPGIbXRNkPbJzTZMJkOAIqYEg7WR/ZAR3ckTiIKKVzZsCk4EJi+QReAiOZQoT9wWuYm4RWUQNpLpi43jCu7lYikiEjOBIfSVp9Sn+eQmShbh12Y4Ss28awf0NgA8hpApur+FNIYMXqd66gFNT4BVZ2B0nF2HXhxUcMKWZaLQJIYvyyFJUQsMAOLDaNhiMS+PGt9bw/ykApJY8COskKqOYVqTFuYYurD4199eo5oQopmOaLcX5CI+aDGmcE9zAyqvjlO9E1N1geeFDmaDTJfIZOjhDD/Vux0sntcC6d0fAycNktjipTYA9LkVYPOmJvh98y75d34eKdeSHSFA9ZjOO5Fk+1/FuQ4wGOdnlnqchfzrEGoPJLqqPfpKJeEZ3DjIhU0IVKzmU6mac1xi7J3MU+cvHO3tmK/qxx5wq/aqVoMyDBSlwh8r9+dGLd+MG58merpNWxy9i5jU+YyoVdBxuIEBI8qWMZF5ApOV9dAS7LOQeF29Y7h5uKWIjC7w6peP3cteCCh3bwbFx38Nqny3sFSs7+hEiTyEG6dtYhjwR1VMBG7kzcCcFThVR2qbCTLxNppTyt4fY28bqKBjyooEoqTRRFMOzIY1DIIh1+/ewRP/UdzoyqFQt0xpzpEnV69MB6LRnc6v46VkwCK0QNRQuvRgPG3OaZa6NKdy6MM4O/tJpKtKSxv6RcqBcxXT0iCLvbtooXv6K4afPwBmdMnGFg6OxeHz0JGyqORh12vPDC+EbDT+mDoNGwGhrRAiiJxd00mvaCW4U5xc1Q47AYhdts/Jcce/AM="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
-- 2026-12-18, Kasimir. Simultaneous visitor relabeling preserves
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 2374 "vVbNTttAEL7nKeZWp7KignqoSAMKVXqCEhXBBSFrE6/xgr1r1o7jBCFValVxrtpn6b2PwpN0xuvfkESlUnuJ1/PtznzzzYw3LvcgVCkHi8MejG5nIu2NuQ7Bei8k3Ha7K9ZTzmUDG3SggCOt3HdKXmmwjEFzLwCnW74yrdXcbOArW7odF1kELE6On8Ekt8Lj129wmqioxWVLrE7ic6V5CK7QfJo423O/y2CB0GnCEl5a7zEMwJ2CE0RqErTavYe7FM5b9mGiQnPE8jNEHh8+gbDRLQYVXRhARg/LVzV2UmHKYGmNnVdYig/jd4LwoVIBbg2K2G9wPadTX37kLPBJ+pmkMcAECZxDAHNEv5dmheYM/ZJ5bwCTBbr3GeozAmvcSmqsc8XBenz4TKzGRIk8Ve+GJXrhvXimr9G9SHmPZyJO4tLtECxGXlTEZZwTYrkT805MWMUDYCY9FbgG7IOew8Xosg+xCCNQMljAhZ/ZfnpZOj9s0FuAQMFetShmxmYCrHdHvrBthOTApOtMTXcrXawOwRpS94LlKc2CwJhfgDeTcA2D/Zz1U8hBCConB86646w8vtHB88xDYF1qlkJDnwcRVcFkjYsVFVUuZDkpNCIOSzZPibWkGWl9GCxR9gsW2HRpPmkclt3ebtXDS1yLqsZTn8krnhstbJtFGJqNtNMp6ebxCXNYFAUL81uTjZHGXw/11gn9kyQp+geeJbCzS+erlCtXzQ0ZLBvJN0pQbrInKvHtgEk+sk0iU8UdD/O7sZmbMjnl9rUS8iOTNzbWrSjUJbzt74P2gkoUEnbK/5csRgoTE0LhugF/osfgKU5ylGIUUzcLOZPFoFAvJ9TLwqtHB5PME23JFzH8nLkbdKv0MoHXjjg6PqB++/UT8u5q3RUcUA0SWMhE4/fZiI2dWaq/8WAuC0LFwWK+G8TLmq4rZftsfzXiFrBsAo75mQ44MxcDFi+ub45/Py1+6wopLu3cE1I7ZnEMZxCvjE31pwBlJ+fNndQwft0ymHOB2uWz2fdUN1KKZwyvurzQQ30FlgMvUTsMdUQXVKR0IpR0ItKAguy8pr8Q9VclLz8xczWbHyE75NXt/AY="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Reduction of the terminal score to a
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q k : ℕ} {earlier : Bool}
def Invariant (r : EndRule q earlier) : Prop :=
  ∀ (e : Equiv.Perm (Fin q)) (x y : State (Fin q)), (∀ i, y (e i) = x i) →
    ∀ z a, r.label y (move e z) a = r.label x z a ∧ r.swap y (move e z) a = r.swap x z a
def average (r : EndRule q earlier) (U k : ℕ) (s : Bool) (j : Fin 79) (i : ℕ)
    (x : State (Fin q)) :=
  umean (Seen (Fin q)) fun z => umean (Fin q → Stop) (r.endCost U k s j i x z)
variable {r : EndRule q earlier}
proof_archive 1129 "nVRNb9QwEL3vr3jHRIoi6AWx0oJotUhIcCkqF1RFbjJpXBI7sZ2QLOIEQhy5cO4V/tb+ko4j74LYAoW9rD2e9+brTVxF2lADWZByMhc1ospgCZM+U4MwUigXIzrDG7ZtP37ls+XTsdY1H6/4+FQqPHjIFxk8FuDfuxET31864QiR9+ni90w9svG5HChtddvXwkmtMGJ1YJtiLGcik4qBjLgk+BwsriBnwG12jrjCxcQ4feEEx9xef6Okou31d/8yxzAkVUEjqpHdelXqukBgYkOu1ZCZymL1COYtXm8/fUHfkFAZdb0cEDV6IFB8zr6GSqkoPDPw0qDsFTYe+zi7C1ktrHvxV8JqTxjSJVWcaOt+IGzfBH9T1jNGINujKuEjdNz4SCShAGzi9CjmNoYrv2y8gbvEFJ6Z8/VCIPhBVgyAiNP7yaHtKKEu4ZSymeqMR0H8dmg5XxRUojUypycOkdfYWhWnfU3oQMLUkszdlLbEqVfVcsV5+mIlWl+sLLlVDP38AeOv0ktuFV0LV5H6rcyiEx6Q9TuR5pXWlquIQTX/31u4sDaDqGXxvyuzUzj36tXMs4sdmXTXqGCK99KWyhntxb4b7frfij7YNM/MizIlPHnelDD8ED8pZJm12mLtFUqjyN1Pnwou+w/tymxLOdZxaqemWdwA"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
-- 2026-12-18, Kasimir. Score the shared first half of the final
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
open Live.High.Cache.Paired (cap3)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 518 "lZFBTsMwEEX3OcVf2lJlxWFXqUgIVLEAhMQJhniSOA1OSJwmyporcEFOgtMUVUUsys7zPTP/+dtwhjdrTMUvnjxDjFjjeNxah3cpIaZZY3Ynab2JADJ7cilDJxghxKS00qtYrpD1Dhab6zCpElipEqVlZIIV+TubW3+pjSiD9PXxeTQUoiWXh5GUmiuUUqrMVp5biNlxmB27oh7cjV+UMwYtkVHVMcawCX80zJA4PAIlhrA8pdYcqLO2dv6R2t2/4nmwe1b3Ni/ULaUFq2eyLRu1pZTVa5/uOFD+5DFiQizPa/2rTpYIi8vjO2E0ddNX5G0dbrvQ88SjX/5tkoijbw=="
variable (e : Equiv.Perm (Fin q)) {x y : State (Fin q)}
    (hx : ∀ i, y (e i) = x i)
include hx in
theorem hit_eq (z : Seen (Fin q)) : hit y (move e z) = hit x z :=
  congrFun (Live.population_eq e (seen_move e hx z)).symm 0
include hx in
theorem middle_eq (z : Seen (Fin q)) :
    Live.population (middleState y (move e z)) = Live.population (middleState x z) := by
  symm
  apply Live.population_eq e
  intro i
  simp only [middleState,advance,hx,move_at] <;> rfl
include hx in
proof_archive 508 "lVA7TgMxFOxziunwStEeILCJkAh1JMooskzyvOvIsTde59uCEDWCs9BzlD0Jb40ShGjAld/MvDejiRX5QCssTGmipDXEEQPcETmIW+OwzjKIJUPt41uGQQ/8VLzp1DhArPyWQDhmWKI4E3sceR4UuD/wwsZpbxcnkgFV1/aAuXdluA4l2KahmM9VWDAZSBtH0MZGCjKJoDcOO0gUQ4wkayrFrmOICedKIdE+vWASfM0RIdrnB5g+JjAZE684z4I6iHNR3mzCkubRbCmnvWli823tT7YjCaF9UNZ+ARcpiOIYqYbfVEr4P3gkMz728X5qqSJbN+l82GE6nqVvY1Y1vOPSptW+33UuVZzh6nKIoO2PfV+T++N+7xM="
include hx in
theorem mark_eq (z : Seen (Fin q)) : frontMark y (move e z) = frontMark x z := by
  simp only [frontMark,digit_eq e hx]
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Score the last-leaf split by the larger
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
open Live (population)
open Live.High.Cache.Paired.Face (active)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
-- Kasimir, 2026-12-18. Restrict both leaves to those whose
proof_archive 2089 "lVXNbtNAEL73KeaGLSyrCRJCoWnVQ6oiFSkCblVlbeJxvGW9m6ydX4SEBELpFcG5HJCAJ+DOo+RJmF3HsZ0ESnNIdmfn55tvfhJiBKzfxzTlPYHgKGjBGZcwgtXHT/bUdMGZk/RlxjJSsI8uySY1zdNMJe4B0McR64cnLrTaJFot38E1fS9BMzlAeORBGqupPM1AQabHCHOYgCCdw4OQ4AxVAWa2J+zCyBBlRbQdsJpPNJbAoX1Mhn4TuOs3yCDhYSgw9zyDhbtHrelT3uIgi1FpTDaYgkRNyCtSxM5ozCd+F3VSQnkzgx2q3uasxCYZQwX3SIc8cBfaFJ3fnZN1sGGFjC0INMAFkf+5fKNkSNRqQ29ORjEjtQ443VqluloNySk4q+V7A6ZrIBgvm3sOjrygn471NfYzPkEfZzzN0sLtK3B44dZ4q1JaQ1hkusU5sV3ABEh5MgQlxRwuK2oeCydM9tGLZ57xF7DsCo6eHoOOBJlpjLhEiJRmQgR9JQf6AZg6Xps67ooDI1Y6F8FJQEXf0WGkYxH9xfx+4pPATMTvXzCWkRIhxCiGqXWvp3DZudrO/dW+NEtzNUT5f+Z2jFDwwb3GiJHoAqm4qSmoaZP1OPkNqt/Cb9Dvavmd7k1Y3Xy1kmYusR0CzlANx4JlXEmYueaFrA/hCCry3dk7XCveofTw3woE7eYbPK4EjXlmG80ALO8O8xZmtI20NjZlNjUxJWvZpF5j4sXY0Dkyg/zhCzE2yE92rKyEtoIMrdYIIiZShGmMGgmRYD0UuUfT+LxSn1xIm0bmFVUJBXEirWT2nOnXNj9/wgRRMKDMGSWxzs0tTuus6ENuKapU0gRNp2xYxgyxz0PcMimJMr0a8SwtDdbTyWWmFcT23JsHfZZiSmultZWBfaduxRm1A6xuf3T8htehRdpY3f6sPzoxbY8okDiAjuv65CfZbFpL9DM5YZozmd3BtlOWZQQD1y/tCvg5eANxDnGBc70YW4aEclUZNmhP5deCHvKTz6G1OTM2pcF6LraUzqvU1HYhs3t2q/B712Ch43W8M6/+54Ng9qHt/wBH+ZVKuDlfmGVdzkohN+uiEmBDnHfuJdRlG/NOzRmTYZCiiK4O/gA="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. The split in the previous leaf is scored
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
open Live (population)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 1371 "lVPJittAEL37K+ooMUKMDcnAEF8CNhMwISjHwQxtuWw1tLrtVsvbOYTkGgg5Tg6BJN+RP9GXpLqtpTUzZDmp69Wr7VWpMLpMTakRXpf5AnUB+ww1DgDUXlrzGqp3n8mUyHRrCLWf+UbSGjlfdh6UnkGexPc0xhJXwHJVSlNAcCDwrWEGIZhyCdswhOBkMUTpQYygGbIdFiG9ms6vx5S5uv+xUZtSMMOVhANcRtCzhxGRwMcC6mwp8Fz2AKeQOH/wByw6xaMw/KdMVD3jxr7/Rm7TtiE1Ut3/dBrVU8ZcJkyuSaC0G92q8EarzVmCS3gBaVzvr/rwHUZQffzWQhdp7JZpPY8w4j2vPXbJF+6TOPyZxdv0btGW2JpJHWc957iZi7vq8MTPd9XL526ly2cPxI1NXQmOOikFjbw93wxdwNrbe/X+k0Xh1xd4qZSwYkwo3EZsge4b25sWbIHCbgPogsbA6fLiITXzFU7x0L6oftAco6OFrd4mQ+l2WKgcbQMPiCHFoygQpJK2VrFnm67UU/wRsVa8ASxrcXQVuDRaQebeaeaq9/r0SOjeeGCpgQyCxREKnm/gFufhgDpWGvNGwldyxzRn0vyHjoEv/xbWYdxlafqtG6EpjpC5UQjM6OeEic3AoiBXZCD9D3TOMIbarO/b5tEr0cRMbUwXMCQ+zfyAdEOkRs2jRycVx9CT2VPVCaOkOMJtTYkm0fknvMMtxWeHiP689j3jO4y7H7bB54NeKk+gaBrdREwu7woUq/ngNw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Average the terminal labels on disjoint
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 2320 "nVVPq9tGEL/7U8ytq2BE7Obk1gkp5EEhlNJHTsGIlbSStqyltXblJzsJlDSU5loohV6SW5JPkHvyTfxJOrOS1vKr30spDz/NzM7O39/M8jiuxRYec2N/qpQCtoEFHF79GcBiCReyhA0cfvsDLm2lJ6nIwDZ1+dACa1Ht0nIrgDmtIACmUeYNbeDzXyMuuOUMXU0AWNaUIGF5H2QGLVFwF2whStDhDFmhjEByDnKK2nCL9vyojReDCYqrWqzBXslE/K/QyeGQegvMUzpAv5pKFe9Qh2utdvBjXaWhaC18+819CpNI6Zh4FyXcCAMC3Q1B04GRaw1PO7NTsfKVPhvsLYU8vP71C1U+vHk/RD89Eq4w/nt488HXzAjNa+f+XNkyyE/DIawcXv0duIKxIiMw/f4LcIinwIiSU5846XJHx9glx2YoWOL/eDCQ32Tg8PrteRO5M5Gjib5tzVpwLOS4nw5qBYEnw88d1C6wkU77rH6GOmfEuW+8EhYugO1vRxFltkdIkkP84r2CbwU8ohNnPhKbRm47fEEbwAWq1CKTJSptQlvz0sCDCNij0OzWay+gYn36CE2ZVSp1l/DaFTztbGqE48rJHMqqEiHaHyVVaeyqu33Oz9FAtG4URp93fel1vZG8duOoqaIPIqeSFLzMBV4ZD0uf+zURlUX3Rzi87rpoeWLBmX5Y54eXL4FhjHcw0MDBKsK/bgMIchrvro9Q0HeTIPQflAe466q2siqjVGhRpgbYk2EdMoPUd1WlgnOj0MEVUXqCAFQVPYBvxn2H0sdyK8LeOzwBA7N7tGnSml+RPeC0ab6kFAcekT0YxjcmNzau7vZoL8HO15mi3zU7PEmEtgal6QhKg/eVX4C8THtT32dZ2NnpPWdVzZXqTr9yvn92Y/gvcUTiqj6GdDTVYUO00lgzSsI9Bt51VMu8sOAHHZtOIyFQrVj5dhfSRi6LZ4pWDCRdt1/AswYp6u29F/0mQr60MPsaGH3m0ICiptAdbCptZYUEx2a/Q+GSTJ22Aq9xCwUKjFboV2bGCbpnQtbYv+eEeBy/VCauxc/7XHFp41zSzAPDRLgxzVqTRjC9QT5e4UrgljHRmtukOL/GaW9dCnw7T+Es+xoQjil/gyo/0GuG6bew7+A8AHjvJpmxPT2/QTgPZ+FseuSQP4LTrT1BrG8AaxbLlsaBqcVyT5fDLadZizt27th+zBbLEze9ZjIWzwdx4RHj32XK0hGCghpx82DyDw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Terminal labels disappear in both the
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired (terminal)
proof_archive 1265 "pVQ9b9swEN39K94oBoIBZ3TrAC3gTmmHFpkCQ6Clk0WYIhWSamzPRYFuXbp06r/o3p/iX9LTRxXZRoAAhRfzHu/du3tHZZTDUVanlCHaYY5PQQZC9E4ZPAiB6NDEiMxTaL6YAGkhTUooVZZpwuwaOxxwhUCuVEZqzBB5zvpAu9CjYhIKso7K4VJSkmTeO65w/PKDa3n+99ZaLV4shZUAdcdzK334aLVmBBGZ7L30HnfwbXEshjYbpfMF1ntOLuRnwrI5DqLoAdF2vpiJNveiC0RTZTRcrgXne1VWsEbvcV/Zx8QaWkEGLBmqTW51NlTtBTHgHnHfSk7KWiea8hAvV8Nw+vtJJZX7n9m0k4kkh2+Jm/R8p2hOEsdvv3CYcn/RdmBfD+zPjzSvDQosbpDacq0MYYv1xaBRdJVxjkQyPkyvBeONFycUI2PE+NSniMGt9T5JpSePolG+ZZ4ZR//8Rhdd4/Wrm7ElfZVY5Ullm6zYOkUmNIHgaoqblqe51J7Y9i7EUBuIT7Z0der1iNjQholXva/Hr9/P1rufS/wc0jfZEMiqYnJPlXStuRcPqO1VmeAseANBnVXdnj3tV6eksi4oa5KMKoY6F5L2R6sXE3WKUms27o3bdCvg2qX52S7C5Ufgn81XcGJEcaamRbr6CoUaXSSoEVh0ymgn08BvFVGk22VOShnSYlSuYRHT4KThJ3t259CgJKZ+X5Zi8hc="
namespace EndRule
variable {earlier : Bool}
proof_archive 891 "jVI9b9swEN39K94oA4aQZAmawCnQoEGGTGk6BYZASSeLMUXKJJXYnju0Y4fu/Rfd+1P8S3LUhz9QBCkn3rvHu3vvmFMBS3mTUX5tnEdkcYHPOr9vFGEJElZJsmNEC8a3337x7YlvN1Lj/AMHsodH4BOtOPrihSdEgbEcM2MTMCK9hy6mzN5+/wnBqTsSz+QmkAVEnj+IOSQPESuRksIKG4gxpnCmIjzBl6TbTpmpUqkJi8B1L6IeqFEvJsRHUSQmm/iMu5NyhJMRlzKWqkF8Qsu3tX/FXr3j2ydj1LERnXy5Y/2nEe2zpiLB4J1w/t4oxZkginS3kNDbsXTZKZrCxof7WgwpdhXpmgs2ujAqx/D+gMxJ+4LHtl/immoWACqCjxwlmdFzC1soFI3m3SSYXuFjwqR0nWTCkUPJEt7dEj/4+wclrxW3YSobF9K7joUoXUNqbw3osp2GZhAe5SWvlGGRy8xLoztD2xo8HTfF9sdvbOLTncxw+kJ9tK922yOuVtIfAjwXrUTGQND5Dxif7WAnqxpGqzUeZZHUhrXP2kRHHX5NLaTlFQ3q2h+ZdAYcV9A0RznprGelzs9Grw=="
end EndRule
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. The first marked score of the final pair
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (level level_le bounds opened bucket markAt)
proof_archive 1703 "tVS9btswEN7zFDeSgCEkzlK4cQsDTZAhbYd2CwyCliiLriTaFCXFDgJ0KIKMQYE+S/c+ip+kd6T8k8RFu9ReqON33/19R5cpY1UBVWbaUuSqUTncGhjAhS5hAev77/7Uv4PbG7R+ctIpYP6So615ghw5U9wdAf5uJUwgwcv1tx8Iq/H02WqZQyrzSoG/vQOWof1KTlRegYEbaKDm3p3NgitHCB1ncAanHAbhkllZTjGLWM5PYcZ5lOrcKQssrUtoYfgmVDNySBriEfUxsrQIjqVNYAih1BqNgyFMlshsVapLBeeLyGGACt4KCmET0YXbenBKUs7n+RJiU07tyE6pCZVynhwv1Y2DlihbuC5UIUKCPTp6st1pjKjJUsSyUhVkLdbaYq2hMrz69dNzyDIROk2F1dPMIawXxoUmyOhzff8IpXE4P2ByMNxl2vNHtI996zLZYIEYhK0fvsIS1g8PUOkJzHpQKVWGDmrqIKujftQHzaOTqJE5hyXHpl3IWEVmrkqVbFpn09xTU5rnIcq2nktSxzOXs9c4Hl3M4fqyl7URZT3tsiMKvPGVkt3YYCd46MUm/2Go1kXFHMfOJqYuk8rTZzPejY9tIdghzrdMmCYGHh+5TvmpNaUTiZ5qB+yA8lGDL5SPtrxDvuoU+3IT+H+Rcf5Exp4pjJvFJs9V7BDlGQQxHPPOlTFf5/mi1g0WEFXLosBye1aVslDIKqDhWNduHXLlwNHXv3geddrKYhLXVkVxZkylPtoEywp5HANzqCoSE/Y65I9wWpitF7YxIgP7IHF8JhFqIUyKs6T5oCJ1deV2ESnFrnSU2MHiXbeKWTwGifvzh2XffwOzoKW/L7rEjofBCY+BMD2fQGEaJTzryxE+018h7RdM/6DUVmTz67kxBQV5z/foiKwretLoJR1tBRD2eNVt8aYXK1zokwOAPkE2s6/L1OTJXgDp3tGCdH3cXxnR/XGwkyUkKtaJ4r1DiJMniF0Fz2D9fRg9APTC/AY="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. The same reduced visitor trial suffices
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population)
open Live.High.Cache.Paired
variable {a b d : ℕ}
proof_archive 1997 "tVXNbtNAEL7nKeZoS5aVhB+hgkFVgfZQCUSROFSVtbHH8dL1brpeOzFVb6iCG0LwBkg8AnceJU/C7Nr5axvaS09Zz8/O9818O0kxgzLnmXkjETwBO/CaS3jig1fT+c1UogajK/Q3vmAn6gEwo4pXZxWvw7IpCvCOcs1lUu4rke0xmfKUGQz3VIofwreMa0zDQtUIArxlJtS+30sXGN5rzsQmihmdW7Ory2AEqX+DrUXkZZUEDtHzFSe6bxYOgPvBFt+w9VI2LCO89RAXM7Qxfd8PB37P5Kg0Fu09caKEwMRswm7ofGSIP3jWdOaTTXX+M5hffnenoW+rtq1eeTaa7gIWJRpQLeWbedaE0YdovZdkvZZc07UR6EwsiRRMn2Ias3slcchGKEoC0YCnUbLCYo7XqCib8pIZ1jHxuzH8j4mjMmqogJ7C8fzy2+ZQTsiBM0Y5nQHTOzXRSRJrlGaXekJyh/nnn4RHdxyHjx77d9KpFeUhrzE84OM83GNJjou3cIo4AUJRcjkW+I7JU9DBBuHZSmpKp0hJscN0P1PyRgtyV4m28yt4mgrsWjcKlG8H6YlAr72sqyOkIj9cMqx1k0LGDfWnLau3a5QylcQF59lOdFs5y5yiLDg6rlQt3MV1O9acm3LXXN91W6ZnlGHigHJavUwpcr/C0rSRBIJnMKUVElEVmpaEAZDMEfo+1KtN4WYcU2k4b7q6Dy/gvIJPrbYu6IdIDh4QUmuMoG97R1/zr7/oyvmX385aLfU+auKElVhCTqnORca/f9w7kCbgWTxR5AxoEcc8y2KBmYH8xE1DU0s1ddt9pJjwFK8mSxwvosuJINzPntI74cUEjsm84OXelqVV3pMmb9DhRE0qwQxXkv5H0prJBNu+3a6OPkSdGjsRbF+Py53SRgbL/eHYBisQQcJ0GmdcGNSBe+pjrapJUFZFZ7Vd1Jhx2i/WmCg51nb9dn83scX6IqYg114lRQPHHbFgySFYSSighoQ1EzGXHwO78rjBmMZ80vsH"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Expand both endpoint prices in the target
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired (terminal)
open EndRule
proof_archive 1833 "pVTBjtMwEL33K+aYSFFF94JY6CKB4LRCaFlOqIqcZNJ669it7bBtETeEOMIBIfEj3OFP9ksY20madFfLajnVHU9m3pv3PAWWUGh2+VrzHCHawDG8sczS8SWXsI5jiHYuhih7IUahc6bnaGM6XX36CcfTEQAvYcW4xgIqXhQCYXIEG4guFJdnTC5hBywGu6BSFnXFJRMwgchQ7Ve4sSF7FwMKg/BgRIlKYwVUr86xSB3MuyI8JjQAdYVMNkAh2tP0XaZtYfeX8EO2pY/0Jbxr4km+YDLH5Orz11AprWqRaj5f2JnLxJJLbG5yJecaypqYwfQEnqaUUMtSiWI/XQqZleA25aWBJ49PwPBqNSpIAJYTvKWf5Heik9HpmVIiviNbzzUSFD5F9h4N5dhOIPjzYy+VEylXVeaALyE7mAnY8SQexiKR7MZHFCRplzSySSPfeBJUsnQZd0oRj9SP/D/IDIn0dYyuE4rc5BwRh55aTH36gGFP5Lj/r2EWd8pn2zRnBg0sHHhPlqK/f3lLBJVXWhWz0MJnZp2MoKTYwjuCkzTdE16mK+WqJUpzlNYFrK4xcdMYl4zGl+I6hOjKBxJfHPamMjbp238WEDXOom4+vweg11zinJoHuEMKzsfXnsNNsseD5gdInHGRaUnT/ICNyB9pwnR8IYuzmp7/GjDue+GCTk7mh4+co5pwcO89vHGbycmurCjO2Rw4QRoLlqHoTAJGVQgXwcrBQZRjLtmqTfE/9JQPNpEjHgx+O+O3sOdsWv8HnjeO4D5bLTplxp4pIejGwUdZPFfGguttiBxvttztD6jbWFdfvsF+uEmrrKZqTS0/kMGaHLeGwHUS3GXqqnWJA9Nbk3TTLEldCt9WQHq4KkPTwVskSP8UMjyK3iton14wP278fu2W05Iahwpjs62qm772byfpvcLZ6C8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Only the rear leaf varies for a final-only
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open EndRule
proof_archive 1216 "rVRNb9QwEL3nV8wxkVaRlgvQakFCFPWABOLjVFWRs5ls3CZ2Yjvpbo4VQhzhUPFTuNN/sr+k44+0qbTAhT2s7PGb8XueNzEVSoUNaNZgVtISYgVHcCKKD32N0EHJao0JxJcU3X+5odUFrd5wAU+f04aHcAT0i7e0+2iYoSoW0SWEGG0MUcxChkKfmNqggdufYZXAka+x//YDagK8RTagXgAyJbAABZdwARy2MNIxwVcObtF5IPTsIDge02W6XOQJ0LUryHeUp67gjDLMrsVU903WKllkdregqEbjgthlmosNvYKrcE55v38BZSlJDDKoaseAtW29g8d5IyrpDj06h8ztelHKuggkZ8m8zARuZgmVW1f0AHBqSau05EZ7ObWVEue7AMVjpwbPgRmojmEtKcwKvjZcCt8W3LI1ndVwmi69CM2bNmJ5rnCA9xXT1K9u6i9d904VqPT++nrqmW3Ta2bY30NRgSWxGiRf/38btRTzVDvLkYA12WewdGPctlLjjEmS6l3TQBv92yBDuoR4sA32JhnSJ5EJQxG06D+J+QwPcjStXklZBwkH1R1U5m2vUmq2YhsEW1QHcivoG2Q0OvfK4+l97xUkj1wdSE7VrGnJEUOmKg2rFw6y//rdlyWn9nw49HwLf27HwlbwLvUxqrZR0WTUMVxbKHaV2XMLV1hygXM8lL2g8SMCL+0kWPuBFFTzLMhZnFgqrmuZu83/22revQ/fp/lsm+gO"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Both arms share the first rank constraint
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population)
open Live.High.Cache.Paired (terminal)
open Live.High.Cache.Paired.Face (active)
proof_archive 3121 "rVbNbtNAEL73KeZoS1ZUhwsqlAOqaLlA0vbQKoqitb1OtnG87nqd2kJcKoTgDhdO3HgE7jxKnoTZXTuxnaQJLYrys7uzM9/3zWTGxPMEncOp4FkC1i0cweLTdxuOjuG9CKhIF/f3YL1hMdzaB8TYnvMoapqeEEnqhgENQdJUXrCAgpWj5YUkklbnNlgc90zMW1xluNJe1WK6cnwAwEKYwjG4ICc0hhkLgohCSKKUAu+4kEOGn1QtbziLZctCnWs0ghJRYig2wJnXAUS4UCfPSwgkmJPYp+A+gwIsK3Lmna6NHy5+aechi0l0xuQjfCc8ySIiGY/BWmEsYA6RDYdL6KdbkTeF3BZrH1GlyIymFUlXM6yIglG5bmzxTtfh+niLMgp7TzAUb4XA8vDXa86R4E5GGBV2KOjzmcdiioQ8sJDYOhvEY4hKKmYqVUjcKpOqqlbndW4bfodlTFYTvsBCwoRgiDU3azmrnKAlF3QGKY2oL0celxP40IM+XME1MugJnnyEwQn1WUA8xNsb1lf9xupqqDHVdq4b51YPFl9+wZXd3O3r3Wt77XZp30f7Wlom6ucUFl9/gtvMUg6FtvqBkmtfbc3L+EaevNJAH5UgzFGxPDrWfnQllmCMRdvzRp9r3sy36kRegY69YuSTlKYwUUrDyxevVlsMt/p6K2WzBAYThzllUGcyHbbzxhELpm2vpD0yTb1GmvbS3d2te28P3RuKu/9ZcbP2GlJXQnPBaCxXYieqRYzGug9s7BPrI8SI1R4jWzuFNo+ohERhtmie8JTWRpbdSYvZDB06mTM3zokvdRnmkGADsTLdD10H4SSdbl3I5aTLsU9kVZdYtT5dy/V+01VjyS6bSktJhbFQq7ULB/9GYELmOAZRgoQwQYOqL2pflpqV5ySeampIp4P/+MXnbyWnLVNWFdTm7oqI3oZhR4RRFfgMA6eUxu9oLk1MFanJSrdddbd273LtnlVT3knMsDmGVt9defEnJB7TXcmDEZpmccijQJsGgtzpZOG2uIPBmXPpsHDk83gsUER0rd7DRqWbdolTFHf//IY081KMqSXUVG52ab+J2dNysWFuN3MD5q/I46iAARJUd52qfp1lyTrV6DM9SSmyVOOmrgY+FORKv1q3HKmXkeRpMnS3ylB/7qgXSKZoZ2YfBSqvwv7PLA+LFdMxZv1pcmlJfJRk29Oq4vxA0tuc9hekRa0B0n8gp/rJZaTK3WT2Lw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. The final-leaf price is an ordinary marked
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population)
open Live.High.Cache.Paired.Face (active)
proof_archive 2716 "vVVNb9NAEL33V8zRFlbURoiPihRxaMmlEmq5VZW1scfOtuvdxF9NOFYI0SNI3Dkg8RO481PyS5hdr+3ESZRCURtVcWZ3Zt+8eW8dYgRMCHWDITgKDuGES5jC4tNX89R3wZlT9DxnOYJjFl2KlRQ7U0LQL3CETXvhwuFgD0DA4u47lL0D/YHF55+wD69goiaFYDlXEuYU0OFO6MlqgFLvfsAzvZOK6hIRl0wMeU6L5Vr9lUVhs1gQYJbxkUBQeoEy+iuZGzeIvZBoEWyE4lhu5SWm6OLjNxOjb4qEdl//6b/QxttJKNtEPkZJKwCZSqhO2CuZIJpicBI2A2cTH24nLFw6GEWGIJVE01jC0uuTVMkcnNkGkLrbt6kqJgZlsQS5mq6m5U0OM1CGrIjp4oXlVH/39wi3SjGp9vqoOVxna9PZYx1kQc5Lii6pYea6hoc1cFsZrbYbKs4Kmu4UYrdn8BByx8HZRGW4uL1tDu9l8yShA7zCK+nXAVWvevKECwNTDlpNVL2bQdRkEiFQEAoWlkwGpvZBn6IU07M8HMBoTmUynkxASTGHiwadh4LHWoRepEv5uiiG3njm5WmBPpOhV598SSVSpEwkwfiBknEKr31II6H/aRFnxB9Qis+jyE95PM7Nip78hPHwlGpvGsd1FaEn3jxdWUKfv+zoomL34XoPw/csBk6LXWJDq14YVOK/as2QIkvfpTxAoEZCDHiIXdFvuSwI05ympDcYS+wbVnS9U2TykVgxzReJObAmJyokoRoc0Z30BRqivHZgMfXKiQRVE9N4bKKZ+K8e0yft7HW3+QSSDLXsd5nN7KYZSP0OWnUsdX1FaGbAOoZkJJLalCSkHLP8XOvAmJCyGrHovw0s3t+3lVAa+4ZL/q0wG0fewEV72cWUPa6QUAXPjijWY7gGH9qVGpguMZr7AcswgzER2e2H1n//MqeQ6YlMGHv1w2XlCeP9do/EuNpjH3L0MxTRZUc2WvqPr5ulN4rJ7JjBadzAZam0z7epor6t7y+Fxut/K4WODJppDe8zraFXn2unVV3gpm97hzc9Z0ViQ/pO12FBmhkc2Rac1u9WZnUfRlJuL0+ZzOi6sie7a7IYrmA4ntoMeok4DaAsb8ex7+7ETJPOMO9p6Dj1P2CqHgTcoHT3/gA="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. The terminal trial has as many variables
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population)
open Live.High.Cache.Paired
variable {a b d : ℕ}
namespace Rear
proof_archive 1621 "jVRNbxMxEL3nV7wbthpFaQoFKoKEFCEOSFTQe+TsenedOOvU62ySGxIIhSuCOwck+F35JYztfLeEKlLijD0z7715diozJKZyYHNcYfX5B8dVF29VLVtvVF60ZJlOjCodzsGyaYk+ui8x542U8qqJSOQrSrWU+lqVeMbBalrfWCU0nJ1KCAyQ+poNQEuHmS9fFSpz8ZBFTTur5UcM6XsJK8pc4qIJtlp+gmqijRcwWSatTJEJXUmwWescimPIKeMPZePew6E9ne3cOe27zUO3Sg0wbKKSsoz0lKcXkjqU1Dpv1UJzzBuukMbKcaTcNyMwvcd5QesPTjjq50O3nGJmvX+L1ZdvYdXhEWt9sPNuVkobwJJK4YBIElkRMi1hsNjDZfzRnnDC11DURFOF79sxaLDEaC0TR1km8q/DOAcLKlyIWuLaD/mu2F63REwuKB6OI5WJSiVlybmgepmxQut+YsrcPoIHNPSA7oYLH480x6aW/aog0GSavQ9vOepbgYW9vsoyOivsSKZ94Ul47ASbXVOPYsij1ZzIvdHy6NEgXPAq663F7Dzm3of6YU5Umdfu60+y32r5O9AXZ4Owpt+zlPZ+4XK7VyhXUXvy6nFIr0ObGdij/36fvFMGSSozJof0vKdwhtzTnoPtivPtH0rjNF/p7V6aUgYNLN1H0mAEiWxzV5nDdKPAk0t+aMvTAozQpUvtwUHWsnTUViIiDn03wYw6UDBAmIjF/wA8eAaJGQ9UKQkHi27bZ38gOl9fHAK9j9SutV2/X/s6BgLtXVqULgJ3kc89qXo/1dPVHt89pouF1FaD4Zrx0+enHBnRHOt1ekgiTW9ETq1YvAE5erARaDf6aRiJ+Mns+NndGNvRO2Z26uE5eMGPEF7hPb0qlBQwMcZs0/HmPx+l5pQ3/gI="
variable (y : State (Fin q)) (o : Group q) (v : Fin q → Owner true)
    (r l : Fin 8) (t u : Fin 256)
theorem final_hits : finalHit y (row v r t u) l = hitsAt l (collect y o.1.2 true v) :=
  exact_hits l y o.1.2 v u
theorem tagged (g : ℕ → ℕ) (D : Fin 24) :
    labelEnd o.1.2 g D y (row v r t u) l = tagAt g D r l (collect y o.1.2 true v) := by
  simp only [labelEnd,tagAt,allowed,show (row v r t u).1.1.1 = r from rfl,
    final_hits y o,two_cards,near_card,show (row v r t u).1.2 = (fun i => ownerData (v i)) from rfl,space_ok]
theorem tagCost (r : Fin 8) (y : State (Fin q)) (o : Fin q → Fin 2)
    (v : Fin q → Owner true) (t : Fin 256) :
    terminal 1 (advance 13 y ((r,t),fun i => ownerData (v i))) =
      cost (hitsAt r (collect y o true v)) := by
  unfold cost
  rw [← exact_hits r y o v t]
  rfl
theorem right_event (k : ℕ) :
    rearGate y o (row v r t u) l k ↔
      right k (energy o.1.1 true) (energy o.2 true) t u l (collect y o.1.2 true v) := by
  unfold rearGate right
  split
  · exact ordered_event l y o.1.2 v o.1.1 t
  · exact ordered_event l y o.1.2 v o.2 u
theorem price_trial (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) (D : Fin 24) :
    paidMark g k i j o D y (row v r t u) l =
    line g k (energy o.1.1 true) (energy o.2 true) i j D r l t u (collect y o.1.2 true v) := by
  unfold paidMark line
  rw [tagged y o v r l t u g D]
  refine if_congr Iff.rfl ?_ rfl
  unfold rearPrice pay
  rw [final_hits y o,show (row v r t u).1.1.1 = r from rfl,final_hits y o]
  refine congrArg₂ (combine _ _) ?_ ?_
  · exact if_congr (ordered_event r y o.1.2 v o.1.1 t) (tagCost r y o.1.2 v t) rfl
  · exact if_congr (right_event y o v r l t u k) (tagCost l y o.1.2 v u) rfl
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Both rank orders are retained in the
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population Pop)
open Live.High.Cache.Paired (front_cards)
open Live.High.Cache.Paired.Face (active keep_eq sumAt)
variable {g : ℕ → ℕ} {i : ℕ} {j : Fin 79}
proof_archive 1498 "lZTBitswEIbveYo52mBCspfShbTQsttTadndnpYgFGvsKFEkR5YTp8el7LkUSh9l7+2b5Ek6sh0nTtJADwF5pJn5f82nCEwgMRZjnjsI5nAN228/QwgMrT5YU2SwDOF6BDKBOYxgCG6KGgaAKkdAjTbdgOlfQcIp0BNUbSKV+jzltB2kdTnYPv9oys5Bti1mtLqVGl69po+SPu4dd5TlY8vwVEMPYMHtHAUMm34QtAqG/WEdo7zWzxxMWO1dQWCR24/INaTgRcz8VtkjN3R4AYk12jGpV0bGeF7N1Ad57OSKopnJCsWdNBrKMCRl8F9uu86q9GLhxQV3RilYwp9fUK+8nUKDgNEbaOUlUnN1Vyikk2lIfmbUqKSykSClo6oeHAxiZ7kE42c52dAJu4bHqifLrBFjiuRykYHRagOPmaU+zF8Z5ZYwLcdNRlsz2l2y35lsGC0xh6kHqOKEor9fqhSZsMz4rWj7/L2ZIDMa91OkCUV1/JPGcaU+NnrF1DT3tk+VkhakO8D60hgdTi34a+L+/FtWHTmw4zB391JgtNfi+936oUdcrLiOcfv0FLXlalt7AxrTIwNubQ4MNPIf1mZ8qXdTpu093vNXKHUZv1O6vsCer5rADmM5fbwzRu0AO6Kmz1doeYrgy+QNQTt06LWfJb1+/Q2qLcDBGdLC+h9i0OGtMZh3mfnnuzplqIyOQcCSUjscBN237OndyQpPh1p2eLpZ9p3lOieGIDigAYLaHpkdhJcAzDyANIIcXT8vFgyX7CtaU+0pYOfxpGemUUTtfCJUMpUTWpDhijDGtYjox6ovj1K94EI88DRqpmZRFDG+d8beLMe9vw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Reuse the single-target and joint marked
-- front laws for the two terminal credits on the final leaf.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population Pop)
open Live.High.Cache.Paired (front_cards)
open Live.High.Cache.Paired.Face (active keep_eq sumAt)
variable {g : ℕ → ℕ} {i : ℕ} {j : Fin 79}
proof_archive 2116 "rVXNittIEL77KeqoBmFsE8hkwFk2MPElgSHL7iUE0ba67Y7lbrklTSxCYA8h5BgWlsA+wb7B3nffZJ5kv+qWNGOPITnkpO7q+vnqqx/J5dKrG3qlpH9hrKrock63H/+k209/PPg+N5Zmj8Lx2pXd01+jXGn6TRYmZyeU7GlLhi7ZSlCyjqfeDyRvIWFPj5/gssBliC0QfER0+/l3ShweFt41Je2hlnc2s0e4tLj8UstaUcKyvRAprIg8/LxU0tI6IHhLjnJqaR4eF5Qoq/y6JTeejqekZVEpONPOq5Wsapg4XFeusfVF0JlRK+AgKV3ZFLI2zkIQkt3IQj8zRQGXpIdMT1JJStxBU5dU1ex+rqmMcflxIoitE91YkpTR/CkwskTGIB4JxiDb7wzR7Dj5wMmM/vsaCRPEARzcBxruQR/YGLgwGizMaUr1RlmakGKog96s11tQOYIGiNtR6c1KZbKm5PCgKox8aIT3R9g/BDDJBrK7zomNs0bhFiI2wGkql9EMOOWqNjfqqDgHEXHfo2F/17YimFLk21VM9xI8XG8kcuwb5kBJAkJSV4kUCSOFQAFKNf+B7J2AxsAtW7gvVI3643bqu3vT/PZdQUaMFOxcgcWqo/E+FR2PZybmOH0EYrbCEPXdOUxIdW48YiMSm6lD3VnDtruj4Bnlose3QbpwOqcLzPzf4fSEk3Q+Vz7z0q4V9LNBnWdNQ2kS1PVgqHvDwCMGwWpX5KTDpSoLU4fTv/+QOqBxaGxsQV4XD6TYXiexGWtldiU5W7T0emiZ9CrtN8cbqPh39Hon/TbT3lnkaS/nU/CXLFvK1crkqPsh0hdYFOlWqTJTe0gRhInY6LjEkuAhW0mfV9yPTGFYDhMhxtMQC8CPx08bK9GTv9LdpuCyP3Ou6Aav38DnBpDXrUnPziHQGjGMXQjzqikUNNZirGwebIjjVqzNWA1jHXbXdnDRFcfY2jsoHXBebQLLp35Rai8h791CGfU9dXkyRV0NdFMUmbE3DrSkvQmTtmxBaYXf24b31NntMQq9wF6MzkrHquntpy9xn6BWjbnp2uMqnPdiXLW7XRrfS+/yN91vCAmpzmzl7NoPK5iu9uMavVXxtuhiRC/A0m/SQ6AfpUGS7hiVVWtYHIW58zgExM/swU9g0oX5KQvGseO/DTEG/BbE/wE="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Apply the finite visitor labelling
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live (population Pop)
open Live.High.Cache.Paired
namespace Rear
proof_archive 690 "dZLPTsMwDMbve4rvmEqjohV/xqTuNHZlQtynTEu2jLTpsrZjZxCCI0iIB+JN+iQ4aVdAGofWdvzZjn8Kn8+tqDA1KiswTDBRGQb4+vROfH7xy+0thITme1MWYBsMUT99BGSaWtIxJ9ygfn7HzS4TFoUtRYD69RG3RmtK7VbCih5QmEmZIXcDrdkhD2P6ojDy/7izMUlVVjlt5bSMVU4VRv3GxmTjoC8pr5CMwAuTXm9KVYXbfZrCq2OoIKA+WshiRs2aqVNrFqF4KGClBqMGzj/Sp6tiedfJquWqOZz5BaT2ZHhqSuLAlg0Zj8ETYvcQkNS5JcbW5DlUl1cUjNsgPqOAY45FRzahYWUqeNYilp5ZMqLjQ4LdWcW1Bw1fHHhVdVAB9csbdDtj0IdWmcAShyutMXasSZG33Ik6Kr+Q5YU4vs4/q7iWvEv9WSz37yRvl2pRuWswk+dmq2gSvZSfQAbt5birPcUJuO8SBb1v"
variable (y : State (Fin q)) (o : Group q) (g : ℕ → ℕ) (k i : ℕ) (j : Fin 79) (D : Fin 24)
proof_archive 1994 "lVVLb9QwEL73V8wxK0LUXSEeFQvqC3EAUSFAlSoUeRMncdexs46zEBA3VMENIXEuByRA4s6dn7K/hBkn2e6jZUUrxfZ4ZjzzzTezNuPa8BxYritlQz6BHTCcmcecKUhhDAJOQcMB1DDcAvxrFN2VxxU3aQ066Ad9sKbivQXZoJWQgwPwIjK77XQHUPecLwCv0EUlmRVa4QvbcB1W9FY0+j3YGcKoRvOMTTkc0tG+0mHETFxC3drRy52Kwow2vAJDeCCUrQsekB/wHokpDx6KNAv2WZTx4IgJw+Pgic24WXrkIhyASiVaxq1rJ9E5TxnuzCs4Uf7s7BMohNbFCrXfIOl3aLv7KscdVqESU/Akq3VlYdLzG3FhdPyS3PFEKN7qRlqlBpJKQQHDe3A/3FqPBHWmoclKUqBY6KVIS8kjG5KTpZT+8cKUHJRV3opMIp1YQogXLuPCiIiH1ggmySlaFEgNid8BrvQdzFl1sGVb8olU4RqWHP0i+ilWbPb+C8zOPtNKpIIEMjTaac+nuMOKwa07eDhoD4MbDas8BiOIO92dZdb2gXw1nGz0hsuX2dJlV90W0UZzQwn+C7WmYKXIC9BK1nAi0a9fsNo3SD/riyRsitJhNWVSXIrR+Ap8GgBekNlTpBpMHPwpJukZZnlXjgsmYycYjbVDjrbcnQ8Hnyz8BAOJWGn9RIoibBp+cU8MGtVI85KXkI0xljGi3Efpn98IxKi0MHZB8dcssivVD9f/G0MKBNFQPEWfF3hgMDn29mWIPIfx5Ywp8bCntezA8bCYTD6tJEd00l7AVezwAvJQElJUMOHaBwHYE1LS+FuCj/Db6hrA+WutL2yb0nUG8wzecIT77QJp34GX4e7PL28b7gK7NoLZh++0Xoth9vEb3MTH1tJtEhm39N7UKLhbGOTrLbG9ifmHk8AapkrkL3hzxmNljzTyB7Z7G5rkSnvvmRseRPommt4/nbnmwqRKbgPqMT4JHZ6rHeZ+Co4bVCWi+NUNJsL1Coznd5mw5a516tNVoWxFZcEivqTUSVCjZQa4mHKKKIPZ+Y+cRqJPX1xn5z8vGQOWpbtuBBDpj30Wx89Yij8YcRXxfavN4YQuEyZLHBB/AQ=="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Pack the two counts with seven positions
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
abbrev Panel (a b d : ℕ) := Fin 256 × Fin 256 × Trial true a b d
variable {a b d : ℕ}
proof_archive 2303 "lVXLTttAFN3zFXdph1EEqKUICKhCtEWq1Cy6QKrAcuxxMuDY6XicNIhlheiqD7V/UKmf0H0/JV/Se++MHRtSUQiy53Ef576OY5lAGmYSPA0p7MILlcGOD94U1y9LWRgwupQ+7PbWADyVwLS7CT3QYEYyg02QaSFhw4d1eNZZXqd3rtdidGPySzx70A94W+c7O/45oyLhKWtPwuhSxqvU32oVpqwOIQwgrsAubj+DEs4tqXkETvndTR86q6+3lgJoAWC1zBbKrGGAuZZjhyuQ7/8TGtt1wXB0UEfsjZQpnhs8nlI+EaQ7QCnOzGCO2oUaTyDP0jm8s2aElRImN2H6CteC8YqJzuNgks8QG7+KciwWN1+A1mEcC0ZCWRZ4QydBrAqj1YClxmVKGmcoFeXZUMMmrvKxHIaN0DOJQuoKu2c0xnDD9cF6DItPP2Hbt5kw84nsRqHGwvVJukrDPlDIq2JiMcGJE29mmdSC20M0jQUUmsXfOk7KrC2XqEyoJKACCAoozyQFpCVeSEhNkCdBKvlpwBsQnq2n2x3PPjae7Jx7HJOPf3AY4D9q//kNeobJd2ms3mQ/LIo8AqsZ+meMcGjTt793ALGMVCytCfkhjMx9CPOmfKI0Dsa1k8UUXzsTPkvaNSa6xsyOt6v0urEL03SOTXSnPfu4bpQEFjffoK/ziZuexe1XmAnAie7DzE5zo2lnPAV2uNlJlJeZeYwTT8EFXi4+/mg6bIuz+3omrM8eKBT9tZyM6viCj2uwFfXUzUoKmGhC+OCMQmMQqZttXzNMHjK2g83GgJfsBb0DQjxbzZBOAWWwdMUkVabREz6yXIWUCxZwRh+Rz3sDyM3XTDPSCy5VPZ8s8FpNZfc4i7uJkmkMOJNe1TDkuk+VWn/WufAxpKrIfAFs2c1vKg1EtKtjbDZOXQsreLIUbEeDaneqTV+VdqXRxiicSjhG3RZQxOd61rHpCdrvIKpZjbLFM05ZROJE1BzOQ6yMJYsrqfMma7DfI8qm9UOm7/DYP6mFGBZ3+AJvuNuj6AOKF780ds27w8C3FMMMUWZJjiWJ9u51SyVB4YQuHvKAzIFMycxXZmoqCkKP7I+vOhAoC5UNm9w9GhMlIqMdi3Y3MNzA/Y6EK3+DQJ1PZCudpK6kLpAqX6eYL6oEzi21EXbs90eM9DKvbAy31Rjruh2gStQJb+wnqlXqiD9oWNYgzGJxKvBpmfps7S8="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. One pair of hit counts selects which
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}
proof_archive 2523 "pVXLbtNAFN33K+7SVi2rjaBAaSpFLSgLFhHqDlXWxB7b00zGZmaSNHuEYItgzwKJT2DPp+RLuDPjV5wGVWmkSPM8c8+5514nNIWSsOQ9ETMF3gwopDAHAeew+fTDB08Cx/FbJuAlzpY4nhBBORCYQuLD+fAIgKUwgyGcgs6pwLldEXCBQGYF1KIsC6kVgnuKiYxT8xwsw1OEVDlL9Y1khONLy3AQDnwLQbmij74p25sH3YPNl9/2Vfw1d9Pe3cHeeBNUkSjFMkET8DInHmw+f6tEnAFrBL2r5HzxCifX1WTwzJHuyd1JRC00h83Xnxg3BgwnVuJ6JOyIJMkNyfA9TxVzZH8dLjHSY8gQjdyb1Pq+j8myu3dtxuJiPmWCYiK9hMYswas2g3jYiwulcVQNhO80PjnCy4Wkc6BLKnTEUhSMNjxzHJmwyPEUZ7om+vzMmqrm6FivcO4k1XJBG285HxjwkcZMaqS9QlW/70uv7id3ZXSD6RqBFiIteNKgvWNLGo5ZlodXJM5pOCFM0iScUVoaD92TWAMRiSEVSTymwZuuATXLiN/wLsk6UnFR0rpwHlc0jvOWPo4qpyiziThnWo107c5mT3T2eGcP4wAXABrcGRVkfQKGlbFZt9LbQrcHXZ0e4IFG3+k6iomiCvIZErPtAFf//mk3FK5vB4/Y20zh4vVlFa1i8xI+ILPAyh9UsQWFZJjBoGES5LNABa0DI8hv3cMWoRB8/RBMe5+lkaAZhr0LglGUnJklZSKziBHh3Na7TfyT2ub+bJhCViWJaUea7lqd/MaIksX7Oo9BPqz77ETdq+kcvWqGxwn2pF9w9lQbc+O9DOqQ7+C6cnHt6R0/d3LwoKGbnmxQW0RzqmffpOMWE4dJv1xZ51Ql7h5w4NYdjbEnKMNjsoVNFs+DcdvwsmvPlkYwCUzXSQlGF2iSjbTxp5u6zh5gm1rE9EoX8s1HZ9LamkfwX1DTWoNakQo8D/J5YDYiPGHQcrLERkuxxL2RSb8sSkwreP3PTq9ue8u8szzyTcuucnYYju+AXLK6HA0tZFTEdbpQrLgQmcQPjuEQ+SBTbv5bCRsjo4MCcY2leqgsECloX9z+XIy3nu53ElzewjKeGNetyJtrGIkk5DQ1ONX9DutdI7QuYZpGivL09ugf"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Recover the exact two-count histogram
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}
proof_archive 1584 "tVS9btNQFN7zFN9oN5aFOtCoKKAOMCGUga2qLCc5/qnuvQ7XNzEBITGgqmyA1IWZF+jEzgP0IfIknHOdJk5pSxmwEvve8/+dP1dQZUnDUm6r+Qzvry5xiNfLGX3A8YvSOD7h6vIEQcZ0Zq7OvmH16SJEkDOBT56yYXwPe+AnKER8df4RTYQMDVaff+BxiMOWuzr/KoxcrDah/IYQmub3OWxqcsJBhLVYmXkTQ2a7ggyrab6SqgmPcDjEeMlWbYPjeq6TSaX1idwpKw2hJZncwmYK2dywZoLhUzxLOkr0JqlLkytqAxL9Xz9Rl3rWnjgPtsIpaxanHgG9TSeOA0sMMYhXFNdLrZkZduWLjmhQINCkE48t1jPLWqmLlUvq+WSSVFkizgvxzk9MqtS9KWWYFKnlZASjTrKvv6PUkEKKMabt3VYzrouFYmGuHQZ8W9yiKGXixHF4dyTd7JDamr0sFxQ/N9M4K0lNMRggcKlSyyMH8cgRapiQPer+wZ4JvVt2s4eFMHpu3WgtIM74f8C0bj3N7LQ/7k9v6zrmdXz45hqxTulqD6SJ9+P9cENQ14TGt563A0b0d4W2PaWx1yUc+TQtdhr2euqCtjF3QpMmveGlhSGyMgDM98Hru6L1mb8rsK0tb8mLSQ8mSMLYcelrFDqM2uDvHSju+2Znoh6ISv2BymxQ7QLfjn6wRmy6EM0m2f+E7V5Q5saW8K3OMnPjxIxsAu0/wXiJIl2Q1LU74JyUJ6g05WnYDhC88pGLZO4naS2TryPxrOfqwRtLdhIqo5Y43tgpHW2NviNbbW+VoYjZ4iLis/+KhD+szr5AmKmZiv/NTmu9M5Vzljm/UX0s/O/9Bg=="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. The 64 leaf combinations and two target
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}
proof_archive 1624 "pVTLjtMwFN3zFWfpaKIOVIhHRRghjbpGiB1CkZs4TWYSOzhJH3s0gh0gsZk1/8CeT+mXcP1I361GmkZNfJNj33vPOXYqMrSq5SXYFCOsvv7G6u6XeQZgtxDIULj3FN/QaFxIvHxNwbUPhs+DJ6Af45ggXWM1Sg94FWAUESTJuZ4Kwo0iToDJKJrQIx1FKT2yTqKCRPQWTaJq8YHL2wauAPOelnNpzLqMN00xlSLFlCAFbnDtAG0ulBYVeBuXgmeP72mnC5bT+CnegF+YyvOKQhpepFh9/4MX1KabtPr2E3P69p5LUcLSEqIspLDluvS+ZMwHz+g/9PdhgMiuAS/K7gTHsK0pwmRJSD3HJ4sMV3c/PMOx+ILYX3n1mVBiwZMWTVfFiZJTDZ2VMITPCUGE17pIPJd7xSGnFdas2kQN2LinxNK6GW316wm/3+GkNpyoQrYhTDij8KMuqMtWd6LnyXxZcx5ijJq4IclrQ1Jo7sNwFvQ8GbTeoPcmHxVi7FvbppDw7bIWA0NRrVUam8gwp0VmdDukTjvqrmJjbCVncZk39MIWRSJgaEdi0WLhbEtZ3CqVleQgPpWo3ErUFFUNJcvlyYp7qTKlq8e7/2F+55XqZHvUqk4kxs7LdNbqAS79jmB9zwnXKdi+dQLb1D1Z43IPaj3nv65l72SmyrQvvqsEl14Ws5MMrWkx21LGqvKOlGX//p7N4Lk7iz9T/FUcbJKyfssdOTNdGudF42cyyQPPmGDQai4b56lTZ4M3+ElD9kdsfHDZM+M/"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Three terminal comparisons suffice.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}
proof_archive 3106 "vVZPiytFEL/vp6ibM9CETUSRxSgP9BE8yCLeHkvTk9RkJpl0jz2T2Y148CDLvpuI4vF5EFTw7v35TfJJrKqeJJPJ7rKu4GGS7q6/v/rXbZLEYwOfuQQuxrD97if4+2f+O5thCgs6jZaAkMIKLFwwIaa/wH0GkKewhDEMoc7QQkRbCx8Sb9ieK4wBiwohQnUeH9ZpLOrRmqTAGZ3sVEdrWr3MLYzee592vt19QOuG1l/63BRQ+zWCgQRm8d4LJC/Og9mqNFN8UYOHJhis1mXpfF0RU1Tldl7gF8YuYU1KqyxP66CV2OMzUuA8rmDqGvQ4Iy3P940cA4gyIj3dAQ5u139KSbJhhLb2DhaQLWjjp6bCCjLZw3VeZ7B983uuJts3f8A3R+sJsb/9C/DGTGsY5LYIVChq7VJdoPwSyM9NPfgavaMj0DGwdE/SQ/Tv5ON7FXiYhNwnrs44vFkoJwlo0QvppbFYHGV6VzHZYAgNfRSjwWgwgu3dbx3aSE6HpE+oYo+KHH0lga8gEp2Hev70q3XeDC7RryA6MnqdURmQ3dq9XNuQj0h0q0Y+0h5LeppH6QWmtSYm0Mzh04KzmM+z3uGu+mpTFBtdXZuyH5XL46jA9vYHuPSuJBBSbiIptVPAJbVEdx+l4uL4I6JER+EIuqT62npb29QVs504HVSb1YrjL9kkb+pNiYNqvdLIobtPX0y4dDCq2SgB7PbXqjQeNQ2YfTZO5kwPe8adiLB9/Quc75orpaOlHA0lFmlL7oUjMhdjQyqSizFX2uxiTO5JTKqpK1uvD/aJEsP4iRp2hcyzcq8iDjp24Uw2uu3ZpThMEzN0x55Q0bmMTrFKlKmzjfZZJaG7hleHmrgSFgBTlsWG+eb+hZ9D1Ml13LJQ8PGmhqbdVvmqBGdJ6tUBtypNPgurAEW1jaQIkcqWqlIZqm5+VasO2r6ZOtSp1aulylPNA5D/U0Ojd+dqKJuSCpXdoRHCVTFhaLSeSL9MBkMaGgfVPQ6mq8NURun+tr+B6CQbZpYE738NzTNBM+SROP4Q6FPAfg9YpPegnwL5CPDz4BJY6rhs2YP6MFD2c7dpQTKyR3EdaOnxGO+kmQe6uaG2ifT+euYZauwc4V0h18bPsf4kn+eP3OGLg/DJM+I8PB5mrEEcXcNCNNPIonxP69zZhzVf3/ta6RmMtnffAt2mLk0ZMkhMSZYw5zHd7tvXvx7hEB9ivuzuERY7JDt6kvTbP1n8hnZ3VAwJLBRUyG82TlfOuRNVI1I1GA4aQ8PsZj+927Kg2f+fnm6heNpbm73jF8/29kdg1xbimiQZFbnbjTrz9l9OJHA6beXCoIyGFuExuqtoquDSEUeoYI9pbml0O09do6WJ3pFmXHAkTo/lQvtYi2x7VXb8CyrJmHW1NnamnVe9JX1X/Ubk82BKWApUnewdOXyKxeIcMrW9/Z7cSQo3XeLsRD/HUnXcVC1j30zQ5Sxq6qfl1dk/"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Expand both terminal acceptance tests as
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}
proof_archive 2889 "pVbNittIEL7PU9RRAiMyhg2LwZt42Cwkh8WB3IZBtK2W1V655UgteTzDQA7LMMfNsvsGgVxyySn3PEAewk+Squ6Wui2LwOwabKu76/er+qqV8BQkXzElGg4Bhwkc/vw3hKDGp9+EhPFPT3FV2tXP+Nzg85tSsBxUWXNgsIAkPAP8BJURq7gyViZTODy8gzX+PkA1gmJRoc5SiUIChxoVMpEqY6yEJoT1WYLx7LhYZYon5Df3PGf4/KpY2BjmTPLcuifX6sQ5BiW87LLoHBr8oqdoHI2hwrA++sdjfXCOPo2AApVxaVLbsuUfGFHZHRJQH0LgecXhyRkKFiXfAMsVLyVTfCiiYA6vDcBwuP8b5mWxxc1Fa2qiPaEFjCxIa4kATX/Ra2XWO1pjRgGBKjSo9QjmIEKdSeCw3o3Q09pUBXQWCJMJNQxh2jOClfn6aciMogMydGyC6rrYo/GMIW4vumZx0FvH/yf2XtQwtTbRRt+EEQ3syXHofTO9DAD/4iWreAXUXX3LWuLrFyh3cCnSeFug2JUNpOSpkJj+20iVTFbwLIYAE45ZjszAFBYt/PyaLRUsC7kqZ+VKC4EKNSz8WoGHTqyFUEImsUjTuCQeQBZCmeb0DXvxYO+6eHQxUkzC4u2X5D82zmnzYO+Q9ZgMPjEUMx8vmdgmQ9EFGwUzmUQ5TymRFjoMP23jrsRmC5cICm3oRSHzPVy+oDVJtqBWMO+JHO7/AqF4jHhddRRcF0KquKo3cPvtM82q/ZbfwSWCofAJvn2+GuCmITmhhzpETg+7gaXma7By4s5G20bNyKey8KkMDSJPUKKFxrJ/gP6iR/81rQ8P78m0toGF0lYCu9laIwbakWLb3MOM0ERwRr8zFWHj6wXBaroUF7YJqeXIa2PqmUHTIVzthFpmMSIPtzO4oFmMo+wObmkO/MqXImGLnMMMd3ZHOxe4c2Niu3NozRDBf+CCgn5ONvEU92q4wQ6buq0L7Okbj7o5Vy9pUXvPuy6RjkxZSx4XvpCrnMe6Tx5xxbj6BOya5kV0bkiM9bKFag/GeNBdYuQA0YMqdEMsoGG1KFQ2UxQgXSqGaCfXTDuvBstK7OjqiDi5ot7wsrgywCDPUd6/etuLsHf9kr/Q6rw+1WlvR18rd1p6/LD6mhS9W9CDyoFD9+Dh/v3JpUp2hsZqtyD7z2ISoyFoJI8Hq3N4PGF1jYwq/Fhz3NNUvmYt0yJP3BtK+/Zw5ga9x46XaRpR5w0c6Rlvxz2XxI4k5m/77yhhVO03G0OVI6neq4qRC70WX0kU/XGLP7KhWyxsC+uZc8yREZw2Pd50XtsrnOP7GdmdTBm9+0ymxLVkMkWCkU7gk+Kk3w2KbsAPd1ePeu1s17PsKF57Kz6Ch+17rj9BrJPv"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. A pair of mask constraints separates
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}
proof_archive 2749 "pVbNbhxFEL77Keq4E7WsZCUQsrRIthFIXLKWuEWbVe9Mz057Z6eH+fHasSJxQJFzCiAQx1yQAIkn4Ah3HmKfhK9qZnpmFicI7FiT6uqq6q/r52tHJqbU7WiypRM6cy4NaGIg7r/+AVIN6VOb0fSDD7Eq2tVHkMtGLk0lpkeEn8kOyqe7zBRUFbUJ6GQG/f7uK7rE945KRS6OTWEi2iJCYuPqaWaooF3AFq9/okoXa1N9Yte2IkM1XR5FwJcZXbz39OZk3oxo/+o7+qw2ZfVODH/8xsvrZmlXdKmoNCajSVxnZGn28QgbQlv1OAiOn+DflUZ+ro+qxLjCbOGW60JXZrnV5eaBefuisDoVzKRpRRGQy2Zm1rqyV0bygVRRiSt+TxO+g1VSu1inZbdfItrxE7JBgPv9LBFoZCwnDGynvXWTaNazeorU0eoGIUq7zcll6Q0969AotyoRKaysyxTCKnZVkja5yAJu5lqHuOXbXzivCee1lS1qkVxKohMRA8agBOw79gWlkt179qb7t7/27ok38edBTjiC7KiBbtprE7kzi4iGX2k9x908L2xoRhOSQPzcraS26ai61WFn1nQ1bIa2Hb+l8awoss0cbgVoU52dFKXTThEIDQIt2i+jym3w5eO53oY74LGflhZx5Bvy32COYN03SAKw74++XQaQ9ndvuEg9Mp6doMPWDU1hcoOZiWgyp4tREuTIeeFyQMzuh97MxESQCqR5i+XifXkJnmc0E0921G24TM47qEE3KnOaaD8XnfKiU/JJ7Wz989Js4o/2Q1Ts6FmZMNM+APwbWtoOvaL/GAg4ZJQXLRpEqW5yc5wXLlqWNSj5r99PZjwcS58hDMmA0BdjMhBHC/p7YQqntma7rDN7pdh0CavUmlLFrtBputRZtPAdUBU2Tw3dntIZnTP1AcVLj4dOF718NpDPF5KF2xgup1I7NMhLul3zXA7WPJzng/VG7P/8EUb49DtNK5kvudNQX2bdEBQD4RGtsXgEJglpRmB2rVYqDEbtp8U0gJUsV4p9/BKB4BzAuy3Shidr0ArbGkkpSxcqZH6JlerKwWvJLK/4yjrPkW1Why5bYwDjFFpYFw5Yl11vtWE4MOT/F27lw+1ffUM9xjZoz+ojd2HdEF2DbkE6JZG+2DHMHT/5DyHNJu0DMm6evEQ6nP3hEDznwg2NhFMObLisPUNGfnPmx7nhwMPnuOW/9i3uOFpeY2FCv9HQNMZwSBJEuQ43pjlud0gNdRa7NBq8NW0NeqbsX3n/OgRjbfs6BECLM1R77jhCk4+DAK3S+6/Yf9Gj8snyrdOMr++Za7qhF2NiGP1dpJqrKyaKrkEhy/9CHPyRHe45thKy6DrNxm2jTUBfla4rF0jPcdv+DQ=="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Evaluate the two owner classes independently
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
proof_archive 1247 "rVNNq9NAFN33V5xl8gjF50oKUUQQdCEPt48aJpmbJm0yEzOT1roW0eUT3Lvwl/WXeGemTeMrqA8kkOR+n3M/JJXIG1ISUYUFXus8RtSj4f+XtcITlgxskAxZHD59Z5VAzir/v0hnwOHLHYbEf7YJ9E5Rf9PXBaEUjSFUcBldngFbvIPA1dTJ9sOlTz6zFemeWnSi2JDM1rpW9sEo5YiTYQLR4fNdFPieCzq/KygSRzzyZIl98M8YqQ8OPLesvBGKGh8nE+yoXlWWQlTFdg8lRb7nqH6HW18vMUObtUOTMES772ju5K7XMnNS8kbYeSGMzVi9dHFU1orgnAqtVj36skE5KO5OhvQpnmXH5P8p7fZe2lIUlrsvLzKYuu2gVbPH7Yn42ae2k5IfqdfLmeQFK3Uj6Q8b9vugXLNfKTu3mlOxsXGvD2RQza9jD9Y4qFP946C3rPeTetiU43HVAtCM3v8rVl/tSC+UCvYUVjTN/rmDuEgFx+WL1CWTi1TG3jHKta3YwYfF48JM+hvyJtP9T0y9UqMwdilTwr7gni/PR+M48owHdzMB0wZ8j6ixPqG/x6wiFgiHrz/wKA7XUpWs2njVNTf1G8cH85H530maQnf0VqiNmdT3hNNp76K1zs8O8aST00MqdNuJnph9bnhfLx+mUJXJOMXl7Bc="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Reduce the 56 ordered unequal leaves to three common-prefix lengths.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
open ShrincsGolfCandidate.CodeW
proof_archive 1762 "lVXNbtNAEL7nKeZoq1ZU2h5QRU9ATxXiXiXWxh4nm653ze4mcYSQekCo3OHcExI8De+QJ2HWazub1BRxyf7NfDPfNzNOjgVUYmVukBUQaajhEq65hJdxt4HLqxHA7vFnPV4zAdPpFLTbJe+YHddKp8KmdqPSSm0gMgv69Yav4Gx6DoVWJV1wc2Nj8nPr7vHXKKewGZNK8oxMo3woKvAC8gZq9/UHXIBdoKQFhcHDpzP/dOaf8gbcrrR0uH/jw8P4OVwFp9rD7VUJDGOI+nsCj33IekQeSmPZhE1nLLujaLuHe7KpEp9LDlG7VjGFqxzB2RZyzHiOcHKHWqLY42gmjWAWPRgVpgqJ9DnoIB+9RyaCZDvG2kJEQQwvK7jtDPvCMWNUNokbvZSeceviiDDO2w8rvh6/R11C1F5uFqiR8K26XklPw2sd5CHio7Sc4HLtHGrnEKY/5Fw7B4GFTcmrl6phoaTYwm0vc3Io1IT8NJ8vvGM94HhgnvQ4k175RohUtPWjdJJWGyeNOGiUo6yfLaiH1cOwmmBPh/1dbQwr8QbXSBFr2Ab1aQaT4JY0bBcJsLmGczqcthO4+/ItuNu6uxGXxjKZIVg0dhAU3rgM2EwgjXMfmWxahhRzJQsl8n1eTXkL1GmH3qT9mmnN0UD0+36wlWLXbk/J9I2ehMQPu3x/dOA6bpYqjg/p/WcCIfHO1aMf8W4fn7Luip15g7Tg2tiw5H1Gfe3po/h843RYBjMl83+BiefBnKCp4TP4GNT8E0QL2h/VOlq6WJ+/027htq7HzkkKYg1dfz08gANbNp22PbrrRAumjx6SEkvSRVjUzZbmcY6J/4NItn6xeoUpk7mbZqxZZoEOKdGnXqZUl803TZU4Z66EUtn9W7Q8eRGH7/HoDw=="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Preserve both mask events under each permitted change of labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
open ShrincsGolfCandidate.CodeW
variable {π : Equiv.Perm (Fin 8)} {r : Fin 8} {j d : ℕ}
proof_archive 1833 "rVTLbtNAFN33K+5yRlhRSzcICKhUQBdIZY8qy0muPRP8Ymynzi4SCGWN6Lpb+AL2/ED/wV/CGY8dnPRBKyFvZjz3nnPunXNnxiElQf624qIkcbWip/T6U6UXo/dsEhJvdEpPpNz566JLUzFOxnvUHeYmmx1naWQIOML9MxzG5Mu9meM5PU/Z3JvHRd/BIzbSr1Zyl7JUnBlOqNAl+zoMSRjgOyYSi249o+brNxpWJOY4ar5cgBOURKJZr6imZr0G1ITmHhXMKYmwSknT+AWJQumwPE2ZjMXV3r6UowN8iyCWVEswfG+RiCxU3qvwSORxVbzjIERmLm38X5pWV7P+DLwWFZA0tsljmiwBN83SAoKnZWaw+/2LdFqajBRCVN7SZZMyAE9z+UN7SjeXP22uIr8/V8GC6QRqBioGTANpNhGSR1yXpHSbzHUwLR32ZAnFSR5QlsZL+lCaIC3iAE2fBNOPZ1QVOo2s3MgcmWhYs6QTqNpWX5OqW4KYS6r6VlkB4Kq9hBMf+BGPkhzXj12o45KN3aoayh3grcUPO17hrqHdnF/T/KwrD4gtGCylcb0t2Eu/p5gqK2QLsmufu8oxuUosgdLeDsfGnykHxs8NF2wWXJBQKPo4MEZjg0FBl4SylpzTczq807n/268PQBKd0sFAumZcA+/9a7vSj6bXL85uN/bJTcbOPRPG3eVerUZFZeY8LTV8fccIWCQhiiBh35aFhucS3VVzCRcZkMhdh2/Mi6pamH8K26KzzQHFrZw3UaIanfbFOM7eMFkY8oMck2D9KsvQf1FjufWsOt0WkWeUbHmjtgrHNx4OrtuhYV9LG795ntxwdMmHJBhh0fLIeRVg+3DD6PHW9NTWKG52QDxUdp/8XpOV0gJ1SMCxz1P3OvWAnnJRYLKPQJZwFMjNTzF/dCAHB2d7fwA="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Move the shared trial, preserving both its test and its hit counts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {π : Equiv.Perm (Fin 8)} {r l : Fin 8} {a b d : ℕ}
proof_archive 2510 "tVXNjtNIEL7PU9QNG0bWTNDCKMIgxJ+0QoIDN8RY7bg67ozd7Wn/TCK00gitVtr77hvwDtx5gXmHeRKqf+zECQMBxCGKXf1VddVXX5Uz5KDxjRasgODqEqbw7LwVXfQadQnBcyHhJAy3rA7d6BaBQQoZnccH4CGVVtkTJecaAmdgWquLkUUjLyAJIShZ9epCooaryzCkCNAjfi0I7Of1osW6sV7hQWZpeM0k7k+DQ+/BwHDp9877RthKmhyVxhJqVmKSFmp2BkFOKTyhqgTWBAJNPkim67//p6eWnkymkz/u0VtHbzuNsvS8XziXvyieeVzAA7hLFdhDldaEnzVCSUBoIahzwRsXSEMXEvr6n/88zd8CBz6/dU3kbdynMaQrCkBVC0mJySyZOTa40qwo3Nst4K0EAfFDeGSo2QvmJCRV00MlMp1UGmvUHVGWAxXcRZNoElqpfP4EuGSzBgTnieIJnkNgPR/rOQR0ev3vR2iYnmPzVMxFY4tcDCJTnONOeM6KGon+6BjE77vF9jQwpfhrerWgZGmBWVKqDn9dL14UPqhNjERgFDCyfbXX60ZfwNs+LTw/XD++W6tgt6cL09Ndc27tGy3eGI/cJtN5JTjOSywTzeQco7Ii54GnRp2h9CzdOO+WFLcmDCk9HdZ3KJr+ivFCMcXHHqWhoIx6Kma5SQWCyenJSXgaBIJbODUxtv0BSk/CMaDR0FEId+D+7W1QsQUydyUUuxZUoZLFCt5eXUZCLpAGs8MIzxMSnuWaF0P9FZudYbMXATepwobItnkYayDuUWMeWslVkfmzoVf9UFx/+GDn4jaNjp/pm4/o0CxULwcq0W+ExOhko8uUjx/K6PhnPCe9r8/oh1wnZkjH3JOzF8NXhnQ+Nhlel2T6U6WDBmkuVo8bWozTmNFxOo3pLMimMfXHkB2kqskJsDRv1Ahf8jf9tlo5RBjZ14PNqorURlppVhVGdVvSTJOGjAbct5G+YwSjc62gG9oseD+7G0t9tLdyWBLbnf2ZZe0YH0HmBJmAa4vf6NSTDVHbkTH2qF6V5Uj7RnvDijRcuT14ssuyQzoOnfhJ0YPxiHTJpJJiZr53VdHWL5Fxy3fo0Zs70F9LK3BLADPX6YQLTfvDtmuw1UgEZc64PHSfaJ2KJtGH7r84HOK+O/gC"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Collect the two terminal assignments by the first differing bit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
proof_archive 1939 "rVRNb9NAEL33V7yjnVpRGlVqKAQubS+tEIecWkWWY6/tbexds16nhHOFyhFEL5z4bfklzK4/EtMGhMAH2/OxO29m3kzEYmgViDILNJcCjsIpLrjAxKWf8/cVXw3fMZXDaZR3KVPsANDyohI4naLIqvKKBTEUablYPafOWKx9shlDG435iyBcWrPiSbrfrlMmFcsh1YJrv6wIy6wFic2nr9jcf3fhXJNuhhGmGBF0uhVwNg9f0CXkwYjZVpzBCQMhBQ+DDM4WMDLXdTG1VwCTAYU7wiHGgxnG9D2m77FroC7W5JMGK4bLfuGao87fBcQzcbowVCUWc8GoJ0NbItsRvS7YkEriM9MpOLutVG4LI6aWZJi+/gMA61c88Stak29MKiZfvPFrSHe4KVN5V2da7Mm02KkmTI8OTUXNa9y9jn99jdz6abMHSp4XkCJb44ai2KwrwVfEiDD0epqPTMk5Xr20aOcd0uvml4vkoHfdpWeOhlKU2gsDFdlbvLa8VkOl90SZVxlV2qeP9zbQZCm1L2P6nXcsFWS3qRtGZLvD5GTYfP5BbSHSfsO+PlifUZ9dqRGF1AZiouDYkttxMEdMa3ckZa83OoVYSZqWzuYOubhloeYrNiSYPI4NRUxp6tlSXv3N5gg0UrKxD0FIf8NynecHEe2KPFDLmdQGdkI5be4fmxF8JJIswRCD13qSb5v0T16QcNYIY5odJ8ACUee3WyZDFEOmnN4PIDonDCf16Iqeqp7wK5PLuYiGMWdZhMmEqCqziEUUXS5QI6KuuFTTDDYsBcwPTwbCtfFpdQwaggVlyRNBRxM6x3GLM3uITnfdNelbev3H9OttsS1sgvYig6B2tWutI4Wl7k13wmuBz/s4C8VD9i9A6xL3e9UjtZMyEljNWSPGJC6teGTjxa2pTlLvTdBc2+6I35di/wbr6lMJw4EmWpgGigjTXXrQbdJm6GmiaE3AbLi83nFPDc3ys2vPzIstLflUQjewOqbZVKguaezVTPRzSTNM2nl/67Rd87Yrwzr9BA=="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Count both simultaneous constraints by coordinatewise minima.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
open ShrincsGolfCandidate.CodeW
proof_archive 839 "hVKxTsMwEN3zFTcmQkKFClRKW4mFjZWxkWnOjYubRLFJg8SIqsCI4A+Q4A/Y+ZR8Sc92WtoqwOTzu+e7e88XIYcJyy40+BnMoIQ+1I9vAfiKokuRKNQO6A89AMGJU1cVKNAxJoRYjE1z6FKmA9kPvpXxZwdHwSZLTVAqhI6l2ZAmoPfe7o24aY5zN14o8b8J/djk1vPVyxfiDppiNL/t5qS6OsR5em/yJA9u7olyl/BURo5HV5VJYc4ESw0xDEe2SswKNC+oYWwBSwsFVzA4H0E6xykj/PsLsGQTDRLDnMs9QYLztSL8XVPhADg+OQ1sq79V+rF5EImp0KQToSDmvgct2W1Plq/0X1vlU84xx6hr+YZlXCuDVsc2ZG/fEy5ypeHBeUOnEvMsZFJ6ES1glprfXUDeiO21OdF8vJ3JIbO1bXY3my1eHBZMwng8htxEAQ1MT0m8sq2umRTRFVO3LR1wpx6pf14CK1GR8rr6MPkhLXFdfYKJepvoLPBW"
variable {s t : Finset ℕ} {e : ℕ}
proof_archive 1327 "jVQ9j9NAEO3zK15pS5FFcgJdAjnpEKI5IToaRCwnHsfO2V5rvYmJEBIFQqGH+hokjl9Az0/JL2F213YcQxBpMp6djzfvza6KSUjKkAXlrb8N0iSEE5eY4pW2X7AXJcjFuzX7Dh+/vudjba5x2O9RupgOwL81nuCCXd/hEGZ4wOY9tHXZWhOOnXHw4e4+o8yXQb4iLyt0O2+EeO0O2Rgf7n4MVI1JBXJFyl+ITa5REbf9R3Fnw+fPkxzjh4/4q8brtngZYIPWFn6WrBLF2RtzuAyKCzamMyx2HLTY+cugpBJx05Wdv35CVnjdSR8mkV8IjnpjCie5Isks1rlc9/EVQlomIZ1Nz2nVpNPbYKkQ6pPj1J6kUqRb8lOKFGLX4I3XLUtpknXC/yJdj5gKsv6+7NJkmSlEStARJZweS67W/PO3PlFBUaQ77bxWjHBgOJBCAwTEQgXchxWPR8NYa6vTOqvGcE2gHfxE73hsBx0NQoqQ0pZSOBmjfSpEqlcJSQTekZh4EFBaEiZHTnS4L25PMuoiWbs4x++JHQdWtqwrW1tSVH4SRf9FcZfgIwBmfoqXVU4SSm6ooZwLc0e9hpr1CodPX4yfb8r+g93bod2JawWnxuyi8sbm0CrmjfgOnVOtkSoOtoSbs1djVqtopjQVPVYJ8/kcUlu6lPPH1XEN2COu0iBzok3OV2d21bvEPe1dr1a5KXOy+62K7bg2zm4Lb5Vtot26k3NjI/hRkTwaQxueBNgOOqgPg3NGrn2Lzp3yn36afgM="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Use the same certified rank prefixes for each pair of leaves.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
proof_archive 946 "fVJNj9MwEL33V7xjIkVVm72gQBYaPiQuiH8QeROnSXHirO20SZeVOCAER1Zw3gsH+Fv5JYydstutACmxZp49z2/eOOcFMtZqeDsoCER4VTV45MPTMFOmucH48TtBPQaCKMb46eaAbSbERxTPgJqKvVYKDkun0WPj3wGCGAcCZjldqjjL6daayhMphWM/4Y5id2pl4Am+5QK1O7Vw69KtoT8zJZeK19C7ymRl2jCDqxUSInurZHuNq47CFzyrcnZBMlaE7B4gCSH76e5ragHwSspWpOMbElKBZ5XhTtkKHfZYIL6HEurLQqT1YqBqwc1rm3RH8Y5i3rPMoCrSTDZrhRKqEPa/k+/8SPnl/y3xSgd9/oBNYM3F+OWHnd+Z9Tly6idja9qN6eBXdAEKwdbwXBWe4CxAXq0r88DXzm25cf1ppWRbjpc2bRUvqv657Boq6aN4msFgAzuGvQ1C/8CWynduUG+YmQuT6i7LUlmkZLQVv/D9yeO/by/9f1aGrtIqaUjW5dwo1mjS9zQlmLWtGKC7+uCvdRaoGqMktWZPdE0hRe6suKc5ejOOZprSePuz6Bqa0QblBvE52WGpuNoykWZMc23NenyOolLa4P2hrJwvj+LwJAsD1/dETJx0SUnvxiPu3D5F7gcllid5eJyPt7/om/0G"
variable {s t : Finset ℕ} {h : Job}
proof_archive 758 "jVDBatwwFLznK+ZoF7GwCy0lsAmE0pwKPfUSilDWkq1EllzpKa57LqXXFPqD+yV5Wm8cWkJaEEhv3pt5o2m0QRi9jpfRNqh6nOIiBFejinBcvLceb7lKoLlKmrD//puhr5gY4jf2P37N2On2BNj/vMfIncusE4Fi1gJRqyahR7VTQ8K4WqPIF1FWqfEKFG61P4DjCXU6RN3PvmT7srEucfFJOdt8UOmWJbvVumYX4Bb90SJubZiRcXfkb16/Yc+H4acM+sVaRSq2mt7Z1hbuGrn+G9vgrsZ2Zn+MdqeZ3i0Ch01bXE+8Io64ehoTvJ6mQa9S7uUQQyNLJRYXn5mhhsFNKAO74NuIaByjzIuB85VHzUOyUn95Ntz//MExL5M9brA947Stl07zMQQJWa8oKp9QOdtbktch+wYcfD4uu6lrUXz22f3L+LQYN061wpIuLBH8fH/TMTzKRG2s10ijpV0nvSKcP3JdGKU1hj2I5UmFk2w/IHhef1XCEI5k+QsPCBOick4qz+E+AA=="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Evaluate the target ranks by their certified book multiplicities.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
open ShrincsGolfCandidate.S2769.PairedVerify (books)
proof_archive 1646 "pVTNattAEL77KeYoFyEcQ4vj4kKhtKG0lxZ6Ea5YSWPtJvpxtavYTsitlFxb6LP03kfJk3RmV5ZkQSG09mX30+zM981fihtIqq1CDR7CEh6+/pzCcgVqAwgrmIGRWELohWt//vTZdA2Ya4S6Kcm+tVk4m4X7dD6dpOSzxrRJMB049TI6eXSEh28/HNQdlqsJgOe1RHAaFGILm6aEHaxewC6YwxPIwGPk0iFnQYbmFd1m02mgm2JCHKoai2PgCL88NjaFho4vUpwVPNx/h8bnkEbUHEhlytC3xuYmPtCT+BAlQhNbeUO+ba4I/f0LpLhGuACvIfi1KoHTRseRI7K3ciKWM+vd8o9w3Bu4bK9aFVsIB+99ebOedF+qMj9AeDFAwlaM7/LZmj+aV8rnl+7W0zoh9TdKY0I5GqirHbtx1VzCO6UNJ551n5a0K+iRrFY3XEEvrqorHRgR58i9kWOZGUlEScGAYF+Qth4LC1NFdBNTTHwOuBeJAecOVSZNcOaKv4NQS+J5EolcDO/nFKEVbmFfrl3Oh15LVaJ1agVIFjz2+bHKq6AptyK5gr7j/0UIT2Gkt5jQNOhDUfyXlmOzqE1UYkZd3Z2GKvuQ82PIRIoyQ25kNzZ9e/m29t64frbOTXAtcgjXXGymbLNCcxyxsas8Pfblzh/kKyIDZlNvcrtkCrXH9IMor2gZcbLeVjHNeg15y2FBNw3G3TSadhkIiPtNN+lnXwZntk333I89OLfggUCbiGpXYv2mVilshN2FFI6D7MnkMwjaVL2FqZuxQdxtqp49L6vbVsAd3I4p351qsiw8qQn4JHKVvheaMsbsSZs0J7Bh/iPJ9v0gdbJjyFbUKDRg6Qg9dudgwHsPfr9zfas9ylh8ZP/EUxrf+lxP/gA="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Apply the visitor-label expansion of
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
proof_archive 4384 "tVdLb9tGEL77V8yRBAghvRUCVKMo3CKXxgFSwEagEqS4NNemSJm7FKUGBXoIAuUUpGh7zaVAWiAXn1r06B/gH6Ff0pl98CFR8quNY1s7OzM7j2++XcuE5QWbAltM0jJiEby6uYIhvFjO2I/gLPAjrtdvfob1619dcAQKvuaZYFILhgeA/5z16ifgHiyAw3r1FoSLJr8ASc/x5wqEB9efBGMZqpzDcIRW6w9/xGUGCa6Tc1pxL+HrD3/C6AsUcnASPhDL6RTWv/2NGq6ntTkkXKv49EnZFXGKhvj/QJpsgjT1BZdMPDwdE/gg5N9lPM9A8JCSaNJocuQ2x5YdD6kgrZQhXKJzwaczyLN0CS+zXPr47U3Z1DeHjFGDLYKJbKqj8lUlMkmbSnnJOSbs2RJ2pLaExpIKE7HYtnizJMvNooQoWL/+XZVHbhaIWsfj3o6vPtbipRFLF7AlGYTAUsHgSd2gNAhR4oe5TB4Xj2pYkErcbLcKlak0JZVC7cqNXVsMOi+E0nVhpFzVud3a03bGal/uUl6isnIO3WrUqEiCOYOgXJAAo2VFFki2nVE3Bw1VylJhow3MLSlFACFaFCzmGYOjy4EsgkzAoQ9OvaAIDn1yfP2X1Zzk2VnxZXEGTk+R9UlsIaEutraHHeZyj/m8bV5mcZ5GFrJKpAdDVFxOEp9TfYIs8tUBdTsjzN93W8slLk1Ce+0bwlgQllvrJYLYbYglFCyT/yVuhe5WYJGqizGpgRt0QWALbfCkVCYPxfb1p3uhe5f6rfhusV5r8Mc7kU/1UlVRVL8nxtuU7o57pwWMp3E8wDtFAacXx2In8HvV5U6gb2HSHK34OmVB/AxbVmjswOfoZo6fvymZQKdFyYiPMfKEx/IZnoo4nntPXHfwGX7NA+1F8pSRj7TlZQevr1fvoeoc4BFmTBwF7imqV8gwwtQIpe68zC/wZ6HEG4w/yytW4ETeGooTqblp3cZv3jsqC7Ik/e8hcu1sjeqoyWOkxq8Vv4Flffc1gKmzcirgrru9k5od6wLrg4GsV+8IXU2ixlzlYeBeVPBSJHkFm1GraN+Bz224XlclXKpRocEwBEjbxiMaSOSawazII1+UU3Bu/hmOKGq/zh6jb6Fj3B09ZYgg839gRa6eHWXG5x6p+qiVcia8OC+I+pAZvW8DOZgEQtJZzQLtdVFrifJm6ts8YNDIcCvCGXSUPsW3A+wZC4oXQUhYrft/N9Q+zeRA5hiOmU3oodPQMuY+StWb4famGtgOCkuUEQqbi4HyVdzWuRZs0/BiGMMrkxjeFidwunlbnHUFGvo903EMz1HkNGi/uXLV7+MinxmzWcEnrGOoNDaWzTHJjCJDBq28O94QalouqC4nNAEXOAHmQXwMlfV62etV3sXr6YbX543X2HjFHniaHHS6uN7LCjdXe9jgZJsGTq2oNfZnVqYPU/7uhb/HIrBJ1V7qvYkSbR8rav5IpdPk3M2h9w16RND6P6eov191LqrSj8rHrRPqcF8SexhXl8q2eK1DaeP2M3abzSrNZod+W61+UTjtd+LDUSbo6WCO2Pt8xQGuXDVxlX614H1x5NXI9PFV9RUmNq7piujWZ5f3IlsVRsPTUX1tjZT0WHW1kdo+NPeB5kfH3rxu/TGlP27sjarvUodcYnjDEd71hXpxKUmKJWn+8ik1qrZ4We+qDtnHXI9oy499o1hXkXvwLw=="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Price each final branch using only the two certified book tables.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
proof_archive 2155 "rVVNjxQ3EL3vr6ije7Yz7LRQdrIwSFGAEAQRQisuq6XlmXaPe7vbnrg97OxGuaFocyQSFy5wQAJ+Qe75KfNLeHZ/zAc75EA00rRd9couv3plJyIlK0yZKV78JIqCmKQjeqjHAbEZRvczRUOMOY0pwXz58nVAR6M9ol+U7Vv9K7dwFu5vISqS/UFA6VxRRaM7tG6ParuFHcFEyz9fsTJbiOQpVzkAdEAzRFlyO/VICW6O+bgQ2LXxBMFegmx/1jpBfsQWbaI+HbboD2gE7PLqI9Xj4dr4hwCTDw4VraGiNVTkUXtWCm1ESROQEeucfm+2+QPMuGG7/eKrBPkjbvC6wCFqzIhSXSQigemgMx6NaHyBqLlyzs3QBg42AeCzWXFBE62m5kczXVWhc1XzMvZuMmkBa6as0eBPVl9GM1eSS1cq9t3gaPnyffC86k+4SXqXwX8saEm6PausnJFWgJ24ksXit3BVVcz8EVkl9Tk940WWPOZVjmRcUVKjS1q+/ViKMp7pc2EqYftYTVahhH/59lPgadyOtr5YO6Oti45c9KnXixE8eWKyiSA2resD7f1d14nlJCilrK0bO2sqegi9sLvNJLq5XV9WrCrv1be8ekVI5+qKDFdTQYehN6kNU32aR9kL0b+nkn6aCVR6OCS22YBnUFedV0kqoKJWCDYt9w97MLgc3gTU88uhSFWVTRX0MUVURmd0F5wXLrbTsqPAafkbCKhz30kCkwIT0bWTqFuOyRTmnJZ/vaOB3zXtIGkNqVtlVaQptSm5k9QbFoCW3OTH2vJiB6JtIMlfCHoAskB+242rO2OL2zaI8IknvHI3Ve4zHtHA2//9Z81l4VJ0G7G3b92ppX+CFUOZh80OoZOfOG1Dr4eIELTI/HSzfToKwu6oYXsJsQcUU9wIWqjkKRqCHbf0N+V8c+01PewBOKB9inrHFOF7E18I+gYxBNuLmfANj+VMBnKtmYtWcI3QtpFPNGaNs5MYL/Vc2di4xP5flbn36ACk8333JskSUwz3E4jqPX3fhHyj/Orsr1XWqOP7qxoNtu5xL0M58Fm57Q9qD+lSTHnnj75Ir8O6m1m6mxlBHgybk82tbglzTiepNqWTxtpPkizDOucthTldxTN/gnjHDxnLKOxa0mlvBxDZp6E248zGeCBgYX75S4G34ZoAaPcz"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Five ordinary transitions from any certified
namespace Pair54.Row.Live.Radix.Replay
open Flow Finset ShrincsGolfCandidate.CodeW
open Paired (histogram)
open High.Cache.Paired.Face (fitsBin Passage slack take_step block_max block_nil inc more)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
class Feed where
  row : ℕ → ℕ → ℕ → ℕ → Pop → ℚ
  up : ∀ q k j i p, row q k j i p ≤ 2^196
  drop : ∀ q k j i p, j < i → row q k j i p = 0
  shift : ∀ q k j a i p, a ≤ j → row q k (j-a) i p = row q k j (a+i) p
variable [Feed] {q k U j : ℕ}
def exactBin (_U q k j : ℕ) (_s : Bool) (d : ℕ) :=
  histogram k (Feed.row q k j) (d-1)
theorem exact_max (s : Bool) (d i : ℕ) (u : Pop) :
    exactBin U q k j s d i u ≤ 2^196 := by
  unfold exactBin
  induction d-1 generalizing i u with
  | zero => rw [histogram]; exact Feed.up _ _ _ _ _
  | succ d ih =>
    rw [histogram]
    exact block_max _ _ fun _ _ _ => ih _ _
theorem exact_nil (s : Bool) (d i : ℕ) (hi : j < i) (u : Pop) :
    exactBin U q k j s d i u = 0 := by
  unfold exactBin
  induction d-1 generalizing i u with
  | zero => rw [histogram]; exact Feed.drop _ _ _ _ _ hi
  | succ d ih =>
    rw [histogram]
    exact block_nil _ _ fun _ _ _ => ih _ (by omega) _
def Sequence (q k d : ℕ) (w : ℕ → Rows) :=
  ∀ j < 79, fitsBin q j (exactBin 0 q k j false d) (w d) (slack q d)
theorem stack_est (U : ℕ) (s : Bool) (_hk : k ≤ 2) (_lq : 2 ≤ q) (_hq : q ≤ 28)
    (hj : j < 79) (d : ℕ) (w : ℕ → Rows) (hw : Sequence q k d w) :
    fitsBin q j (exactBin U q k j s d) (w d) (slack q d) :=
  hw j hj
theorem advance {d : ℕ} (hd : 1 ≤ d) {w : ℕ → Rows}
    (hw : Sequence q k d w) (step : Passage q k (w d) (w (d+1))) :
    Sequence q k (d+1) w := by
  intro j hj
  have H := take_step hj (exact_max (U:=0) (q:=q) (k:=k) (j:=j) false d)
    (exact_nil false d) (hw j hj) step
  rw [show slack q (d+1) = inc q (slack q d) by unfold slack inc more; ring]
  unfold exactBin
  rw [show d+1-1=d-1+1 by omega,histogram]
  exact H
theorem five {w : ℕ → Rows} (hw : Sequence q k 1 w)
    (steps : ∀ d ∈ Icc 1 5, Passage q k (w d) (w (d+1))) :
    Sequence q k 6 w :=
  advance (by decide : 1 ≤ 5)
    (advance (by decide : 1 ≤ 4)
      (advance (by decide : 1 ≤ 3)
        (advance (by decide : 1 ≤ 2)
          (advance le_rfl hw (steps 1 (by decide)))
        (steps 2 (by decide)))
      (steps 3 (by decide)))
    (steps 4 (by decide)))
  (steps 5 (by decide))
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Scale the endpoint to allow all 64 alternatives
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ} {e : Bool}
proof_archive 2310 "rVXNbttGEL77KeZItixhCYGLOFGKtGiQg1sYLgLYCFxiTS7FtZe71O7SkoUccggC99YEyCWXXAq0fYLe8yh8ksz+UKRVpT20FgwthzOzM9/3zchUVCpaQ020zhQRcwrRMziE7tW7GCKNp2+l5Hhc4fEnQwy+f8IELGK0ra2NUjEyVWhyD9C9fosBsonhcA/wbx+6X34DKoof8Cp4BhpWsIYKutvfd1nRdwKHM7i4weiKXFN4ah+P2DVNG6kMkyK7kK0ofFSksY4f6crAZGpTYCmFIssjog1UcZ+iyrE8X0heEZFTqFlRcBqCXC27X9wpB6AVpeRF8HUWuiK5ge7DH21NiciEFILOoWwFZDB7hHGgG84MPHzwCIRUdSbaOgHvzGkmBf6XGRMFZN2HP/dGCeuW9+mqPJ3A03SSQGSt3MWEaE5LY99Zp2mcGiRT4/PUZjOB5Zw0WS4RkkghEN+L4qTFHhdAY8v61S7eLwOhX9/HBxY8XMf/XRIqReK/s/XYyzVcAhvRf3BvA7hawvPgmnSvfwVdySVE3e0byAhmP6JIrkZQJofdq/d458wGB6psrG5r7FtgdE5UkbWCXSdCWwjpIsOvBOwZUTx3IT0/8NxnPrdmRUsmKNhUiDh+OXKJp/ebrJfYqS16NE0bSfcOZzsdIpKskTbn1otL1hf2RqkYFQbtTkAZKzWeCefZXBKuoWQKAXwR9HKaTjfns9F5TZUMSoEXI8F+RkdnqKPTQUaYaaOhRrGcZjVZ/T8iaix/dqiPnS5QE+6Cx2NNNLv0ENzOe2DwW9j5r5CPDfEIuCLzQGtgEPv0XUV++moppONy7ZmM+xdOMRBtyfngnhdZyseD/9mktpxh7hTKZfypPAqwdeX2uGxd6vqcDXtkr6Al5JTzXZRcOQh7UrbhxqyIKuZkJdhBZQ7qS7cJL79i8BA5A6ReuDqnP0/u78MXI5ImB8iSUS21mwoDksptHFyyDVCuKey74pRcal9cd/sSFsndGkNJJ6Rgq/SENpzcpE8oLWBZUWUbxnD0RPYxxSJObat2Tho0XgWF/H03e6dBHdv6CPN4POQdpP0PbYXYIKZ+ftz+KMOe9jN0jCPg9tS+484B6wHEH4NGambYNTM3cT9kboeM189QM3I9BKC5UHLce+W7d4q3bScFw1Lw9yJCo6zpnMRuTCqGZfkw4gPJv+Fm1w0smanwkrkzf/wrSB61OlePFd5idW42I26rjaau5yCXEbp3JGMsnv0EQA+XQ5wMmA+rY+bZiMiXLE7m/m2pZG0dUouT7bfQrG4ehLbjvmT3uPNBlXzvEw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
-- 2026-12-18, Kasimir. Only valid partitions of a cell carry
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live (population Pop load propagate_mul)
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (sumAt active)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 2207 "lVXNjts2EL7vU8xRSlXHNoLW3o1TbJvt5rAoghToJXAJrkRJ9EqkVqR27VxbBOm1QC+95FKg7RPknkfxk3SGFOWfJmgKHURyhvPzzTfDTORQdLzNRAZRAaew/fk32L7+lf4xRDf+BFcrXH0rFXw5j3H1QvD2Siph4HRxApB3CgTkwOEpNLB4ApLW21/+wN0YbCkUtNwKKOAG96s9XVEZAeMTVNGtqEMo7I5X8v8EhDEA/ECXKDK4dX4K9BSF5Mj1CjUXcL1Bbalsq0FDBrQr+Z2ACxLae81SvGFgA3o0GU3Btp0IKiX6THWn7KwXbnySuukqbqVWeDD2PqBTua6yXv0MdC0Kjnbae3jZx5TInDXaQLnEc7HmqQWfd4DJhxewSUVVsVQb++m4RA1unusGVyUtK80zKhDcBsyiXCpevegqgaAV8YicEFIjjARjIN3pj5P5GB64Cn4tnfgY1WbAVV9bjs63b/9aJ21ebd/+TaIreSdGrcDkXglULpsAqFhT3G9+Aov/7y1xJKLgb+NkH1WLYext12Rzz0UP64XKKBGXQ5L14Eam1PeYCdXJZ7V986dffT6GxwgT5K2uydx33I5eiVYzBIMlq5E0Vxatx4lDKlhvWpmKczs4EGsqH2+aaoPFVkV73hYQMQTs/bsYJZWwcAmRDAXC0LE75KLviwMkfTsMrSJhFYB6hhao8Q45Lj3HL0HumA2BeZduY5pKWrdSYm2hlNSeprtGGsmznnWHXcfo291A9X1uskG+axoHCXNMgskXGBf1DIZ1uriMMfIxRN9U3BiZ8mqUllobKnzcV+1YxEwjUkIVuIWLoTMuTjIcVQb1aFLRAAmEL/bn0T7n3WgyXX1ukXM5J2hROI7d+IloZnFM5Sl0lGNgeTEMpy4eWs+5ZeL2Ux175H2sdKM4aKSSV7lrpCAKpbve4OwxOFRpzmDS2DVArfL+HRhZN6AVcuylt5sEK4nLMClpmhDuSd1VDM+SptUNL5BLDE+WLqRWYJEEYcIcVQH7xw1viUA4XhwL7McExgu+8kzxNSLPlcgtqtb1wJMQ/ccCXw4wE/Edyv+B7AcmkkcYG+sGfxPXWk4VJ1xfh5l7ERr4LBRm7g/ih1PXdkF9pz871J/hDdLHk2gwMTu26XXih4+GqhLJQ6RJVwuuEhxxdtOIEcGKZcoY7ejUnXRK3jF8iP594GL8kJqzRu+WM3d4giVf9mG4WRhF0wfTYRrh7/cYMXtEb5bSbc1UV5P+MeOwMMvhHZzhRaFEW9B751trgVhgysiPQWu+05oMWvOdlptNTOYGHp89cQGWs6ScL/1WquLkHw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Commuting the terminal scaling and mark shift
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k U : ℕ} {e : Bool}
proof_archive 2888 "tVZNbxxFEL37V9RxBg0jOxcUO2sUrNhBQQEFEiRby6h3pmen17PdszOzH17ghiJyQwiExCUcOIRfkHv4J/tLeP0xH961RSyELVnT1dXVXa/eq3KdcVXyKSUiTaOajcmb0CGdCkkf3ffJE1hsfvgVXxm+BG1e/UmTcMFyWFawfF7UQknrcrhH+GFJ8hXCCFrRgCo15TShzctfGvt+Z9+8fmNCfSiC0RXBMmab13/R4YBGVwgVs4pX8F6KOsPyO5JKchocUyWmBV3YeEOzY8Ix7JkXmH0l86u+E8xFLupIpBU9ODruO9kcQh0kFHLyaBYg/ZCvtHMaSFVHKcsrHvFZVJdzHphoRCVP5jE/qVWJExo94xVYX6yH5h6T1l7tUFYLXv4rygYUekDifTDevPqjQfl/Bc58vXtLQtaloowfUcYWnJ7oW2Mlx+XDcqwTMm/3tiCFv39EiYnPanpy5GBxMbW9hSjmeQ6oySuR+iOZPJvnnGbEAcZzumyBqvD1iVKahzdCaWJ7BVafiQUPv1AFwKMy1OERxmIsqAAZ731zcH+fPsBmUYqYP6xJX1QBUb3foFou6UIf1pg0iEiQhLIGPlYUgK4Fw4sQ891b+5K5TFWekLtgC1YbZtXEab0BcMnG3Blt+PmUMxmZS5zdVmTdsBLPtMxMgGKw+3miqrr/PXQH+YrFNVXzqQ1OZZpTOpdgR6S5A4X26NF2C41RFh4Muzzgi6M74Bi2PO6z2yLbY8LdMDIBz61CvqxZzcnTJJj5IMFa2ziXPdPIkWSGZvQzDhg+uFAGt5BLg0ev+Cta0wgE2W9J0GHsvIetscMPfWLNUZIeeiKNJAclWv3r8I8p8vvJvMDDLUl3n+Kd5KyqRMzyMM6Uqjiw8PG8QS8FT19ortv39Yux1KB55zCum5v6Grf0Cl4ELalAjek8N8/fKilS7nYarWacJSAXNtC5tDYvgdYBbX58Y77uAffY6PF3o94d7VqR3lTBU9iewdQUyd7kAFnZVCdavccUQ2aneuHjSr3Y8j1tq+cIZvedpDcvf3Ka0unlPDUlLXkq0DN7YnPVxH0fR3BIWhxdnOY0vKdoYjrI7f3g9otvErkV+Oi/XJSiB+qmml0GNyzfO/91m/+dX2IYnpF31hbWW3azzQMx6O/ftmjQKZTVmAS26qKr+ple+LR0dbdOZ1h3crWzcNnMwv40tIL1GlZDjGF1NZ06r3Yyum5mvTNIKWrpX9VMJqxM6OIpP9chng/p262x9T2UURpRfyoXrBRM1v4tYrFq6E8zm74quKxA5xn8Oo1fH2V+2wmaaWZqR97Xqsy1Fma+Pbu0ZwsmkqdqaUQywdSEMmjp+9emHbpQZJoxeePDgT5cucPXx6QPHpGHRwhoqzRWDPWJH5iHu7934tnoGs/udHSxc7TXpLLLm0jq+kVkf/222K5/WtIhatNPm/9QbKqR7s/+3j8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule
-- 2026-12-18, Kasimir. The small table records the second-half
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live (population Pop load bracket)
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (orders)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {a b d q k : ℕ}
proof_archive 2806 "xVZLb9tGEL7rV8yRrGlBEoKkVqwUTpzCBxcIgtwMdbESlyJtvrBcqnYNAzkERXot0EsvuQRI8wtyz0/RL+nMPviILKVAC8QEzH3Mzn7zzTdDqVgUUmRQ8bUIwVvBFDZv/oTNb3/Q2wfvFFd+THKYPMCJhNROv8fZGsevZMJTULIWwGEBoQ/TAeAfD8NXfAUj8BRfnShYwSnQ6bUPM7d5Olzj2cZg5AymM1jcoJc6j4o0BL2P06pME3p//gRVkpVwYdzMzZKM0oFywcRJpFgpk6W4L6QrEBCZVZxd2ogeHfWj1WF4MS4YnJvf38MljdBMh+o82ICzos4pDON9BJcYsbGbaYN7TDbv/tYeD/UNweIGikys+ObdR9y0d/S5MC5wLkWU5ALqTPCcLYt8JSGqcyhh9mRrcU2LVZ3ZJWRKL6fAaOMHRtwSoUWe3sBFin4DIwdMUfA8D1/WqRiGSRQxTAXGxSCeN1wXayH/P6o1HXBsKN8iei/JONtF1u7okojlYgWei1JHY6I0WY+B+YHlrlLsVyGLoOG3UvMBXyykWMNPXMnkmhB0CPi370EoIijlHgYV9JkgSSUREGUK6Xp0BJiPHLzJdPPmL//n8dEIvuuy5RVlWVSJEiD8ziQy1GslqiDuCk+klYCRRvZMSJVEyf394arJ7gmODA0W4ObtawIfQCFDISubNH0UdwzuQI/1lQHefQz8YKFN8H0Q6qJ7SHONcyH58koo8IgrJwLlGg8C6M3H6PoD9BbR/wTJeajDijgx3kXtOVMXUomjF0XZEs41opIYQ9+E143pfYD/xxazzkd7uUf7h8C107Hv6O1VkRRc7pYA/w9l1MahbSZWIKuaY2ZCTeWlveSUesh2LTlTyZVwvRiOHz/p1lanFTD7UH3GQVanunLarkHcM1EpuP0i3Du4bTNyB94ZTlr9EdATH26bpnJnYy5w2lXZHpZ29/TtrPdV9xXa8KSWlEm61+nsPhqUVpD2W7DP0ql0Xw60A9xa3LAlr0QFMeFv5Gm/ib/ABXY4LHbcnuub3UcUIBfXCmKFnwALKcauCKly8jGATHPRQMzHqWt8ThtnOgjMAKPDRumHjc49d647tD4IHlZyEFqMqZoDV3De2e5+yVnniefWSFzzpTuyFRF5IN1hcqczjWA6c+hCGvYAOpd5ITOW1xlc2MzPuz86Yh40yz01L3n5TdS8U7dfq3KSSl9nrZi2K8Rw0Ka9qeAzyr2uc9LuoBHHU/SxV+UHtlc2GM6Hk0Enp8PxcDJUkueVTpJeZVkREkYFT/1W4233ZL3ny9y6zA7+AQ=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Apply the previously proved first-half
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live (population Pop load bracket)
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (orders Halves firstFee more extend_le price_sweep
  halved quartered slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 2653 "pVZNb+M2EL3nV8xRalUhDlps4taLJrsJcsgWRRZ7ClKBkSiTtizJFG3HSBco0KJorwV63kuBbn9B7/0p/iV9Q8qO8uH0Y+GDqOFw5s3wzZMzmdNpVWQNBYfUp1fCGn0dUjAlSTkMqx9+xdvcr2j14y/0tdDms0/jk6JaxOfVogmpP9ghWv30HYnIPSx9Qc8O/LqOqKhERjUNaOrOn+m5jM9Fpq/joqrGs5qe4QRSiNB55cJIOnTpLQmqdzJAfG2FsQ8xjjcIF1htRfY9cQGnopjLJqKAcSF8RJXJpGkQhZMxNt+JQ/LVAxMeYYgIvyMO/e/iFs7jRKQyTpUwQ4mUFpjqHatkZeSEGq5Pl0O6ua3wLd0MO33H8y0Fp7C8kPDNtcxoiECHocN2s7kveKkKy2516NAIphNdAjxeam5XVWOleHlbRRvsqQvn+K6fd5o1R7fd2Ssj0rHEjTapKIDRdXI4E0DjAY9wz0ica9PYEymRl11G8VwUHCWYoCMI2uPro6slgioxl6S4vBwYd9H79261v1kdbHxbb7yqKt5zhqYuNKhkySrdOMtff5K8FqmlWJfF42azNrtwRxywNjqVSbOQskYH+wOuwvQHuSgayQ3uD1wRWB73B4APAD2GXcjE5IXLEOSzkhIaPCdYQv8qYHhJMzbufdM72KWP6E67XHsEu4Q0v43SOcYjk6SiplPkxIGX2JyF912V9t7VXJrESGFceB981O4/PIQz6g0fa7tLZBZ0AQIk+AVXS6omcojRxYt6E1sjyoZUHV62zr6fgUMoG3uLUDmMcY8zeqfVu/dHcS86ivfaMIHIsgTNw6PtIQVfCRunorGwx5PaUCCvrSzZjbOG4erdHw+GKhFF8QGD9Zi08AywvdUlHoIxLbZNmW/q/Um7Py+YiFIU57OC2T8M41QC9rgdjF03M4/Ji9+HxIRtyzcDRB93h6i6sgLA0OV5pOYRCJBVM4t+uVlZ7PiLbc24zlGsmzMLrKqOGEqSVri/obv3hI1GWNzp9HI9Iy9wGZ1vhnogQciz0TnwADTg4E5N+KDiAq6WIHIjwSHW9jEa1dtxg9noSU1VWSzpoiOkkc6TumJvTzjPJMVKn1HwAgqx60jqTl94OBGcIerYPdi6i2DbE5Zy2Cb06aaYVivNOuP+Exn3kXNrRvKY9p9EvPX8mvVgkW5U4uT1A1n/1BfgAfvxCe6Fa1J/2WHquawLsYxfy+lMlqmEOpYZszw2COW1ZupU7A79Qxe0B2KvCaxLa1g71Ig0ixWTZ8294y653LyDYAsm++gTHa1VisnePXWGGrZNHWk3plu2A4QNeSg73x0j4fuvy4sbpXPriuRcHAo1ffs8bpaTSeezQ91pptXPv1FTQDCcxeWmWZnjS+z93N7nvloEAWdL/Nv4R4nhYlnCk1YFzi67qnwMVT7+T6p85IX4bw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Opening arithmetic with a certified custom terminal law.
-- 2026-12-18, Kasimir. Adapted from CodeWLiveAxis by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}
def Ended (q k : ℕ) (w : ℕ → Rows) :=
  Sequence q k 6 w ∧ ∃ f, w 6 = Flow.cells q 7 f
variable {w : ℕ → Rows}
theorem over_cap (bad : 7 < a+b) (hb : b < 8) (hw : Ended q k w) (j h e : ℕ) :
    lowAt 7 (w 6) a j h b e = 0 := by
  cases h with
  | zero =>
    rw [lowAt,hw.2.choose_spec,at_cells _ _ _ _ _ _ hb,if_neg (by omega),get_zero]
  | succ h => rw [lowAt,if_neg (not_le.mpr bad)]
theorem head_low (hw : Ended q k w) (j : ℕ) (ha : 0 < a) (h b e t : ℕ) (hb : b < 8) :
    (roundedBackground 1 2)^[h] (lookup 7 j (w 6)) (state4 a b e t) =
      lowAt 7 (w 6) a j h b e := by
  induction h generalizing b e t with
  | zero =>
    change (if b < 7+1-a then get (atH (w 6) a b e) j else 0) = _
    split
    · rfl
    · exact (over_cap (by omega) hb hw j 0 e).symm
  | succ h ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 2 g p =
        (14*g (addClass p 3)+(g (addClass p 1)+g (addClass p 2)))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 1 * _ + 1 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_add,one_mul,one_mul,add_comm]
    rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ hb,ih _ _ _ hb]
    have eq (b e t : ℕ) (bad : 7 < a+b) :
        (roundedBackground 1 2)^[h] (lookup 7 j (w 6)) (state4 a b e t) = 0 := by
      clear ih
      induction h generalizing b e t with
      | zero => exact if_neg (show ¬ b < 7+1-a by omega)
      | succ h ih =>
        rw [iterate_succ_apply',step,add1,add2,add3,ih _ _ _ bad,ih _ _ _ (by omega),ih _ _ _ bad]
    rw [lowAt]
    split
    · rw [ih _ _ _ (by omega)]
    · rw [eq _ _ _ (by omega),over_cap (by omega) hb hw,over_cap (by omega) hb hw]
theorem head_rest (hw : Ended q k w) (j : ℕ) (ha : 0 < a) (h o e t : ℕ) :
    (roundedBackground 1 3)^[o] ((roundedBackground 1 2)^[h] (lookup 7 j (w 6)))
      (state4 a 0 e t) = restAt 7 (w 6) a j h o e := by
  induction o generalizing e t with
  | zero => exact head_low hw j ha _ _ _ _ (by decide)
  | succ o ih =>
    have step (g : Pop → ℕ) (p : Pop) : roundedBackground 1 3 g p =
        (14*g (addClass p 3)+2*g (addClass p 2))/16 := by
      rw [roundedBackground,rounded,Fin.sum_univ_four]
      change (0 * _ + 0 * _ + 2 * _ + 14 * _) / 16 = _
      rw [zero_mul,zero_mul,zero_add,zero_add,add_comm]
    rw [iterate_succ_apply',step,add2,add3,ih,ih,restAt]
theorem lead_suffix (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hw : Ended q k w) (i : ℕ) (hi : i ≤ j) (p : Pop)
    (ha : 0 < a) (e t : ℕ) (hp : a+e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (exactBin U q k j s 6 i) (state4 a 0 e t))
      (restAt 7 (w 6) a (j-i) (p 2) (p 3) e) (slack q 6+p 2+p 3) := by
  rw [← head_rest hw _ ha _ _ _ t]
  apply propagate_error (by decide)
  intro u hu
  simp [load,state4,Fin.sum_univ_four] at hu
  exact stack_est U s hk lq hq hj 6 w hw.1 i hi u (by rw [load,Fin.sum_univ_four]; omega)
theorem lead_zero (U : ℕ) (s : Bool) (hk : k ≤ 2)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hw : Ended q k w) (i : ℕ) (hi : i ≤ j) (p : Pop)
    (e t : ℕ) (hp : e+t+p 3+p 2 = q) (hj : j < 79) :
    bracket (propagate 1 p (exactBin U q k j s 6 i) (state4 0 0 e t))
      0 (slack q 6+p 2+p 3) := by
  let v := lookup 7 (j-i) (w 6)
  have keep (c : Fin 4) (m : ℕ) (f : Pop → ℕ) (z : ∀ x : Pop, x 0 = 0 → f x = 0) :
      ∀ x : Pop, x 0 = 0 → (roundedBackground 1 c)^[m] f x = 0 := by
    induction m with
    | zero => exact z
    | succ m ih =>
      intro x hx
      have empty (d : Fin 4) (hd : d ≠ 0) : addClass x d 0 = 0 := by simp [addClass,hx,hd]
      have zero : traffic 1 c 0 = 0 := by unfold traffic; split_ifs <;> rfl
      unfold roundedBackground at ih
      rw [iterate_succ_apply',roundedBackground,rounded,Fin.sum_univ_four,zero,
        ih _ (empty 1 (by decide)),ih _ (empty 2 (by decide)),ih _ (empty 3 (by decide))]
      simp
  have z : ∀ x : Pop, x 0 = 0 → v x = 0 := by
    intro x hx
    rw [show v x = _ from lookup.eq_def _ _ _ _,hx]
    split
    next h => rw [hw.2.choose_spec,no_cells _ _ _ (by omega),get_zero]
    next => rfl
  have zero := keep 3 (p 3) _ (keep 2 (p 2) v z) (state4 0 0 e t) rfl
  have err := propagate_error (r := 1) (by decide) p (exactBin U q k j s 6 i) v
    (slack q 6) (state4 0 0 e t) (fun u hu => stack_est U s hk lq hq hj 6 w hw.1 i hi u
      (by rw [hu]; simpa [load,state4,Fin.sum_univ_four] using hp))
  rw [propagateNat,zero] at err
  exact err
def afterOne (w : ℕ → Rows) (j h o : ℕ) (i : Cell) :=
  if j < i.2 ∨ i.1.1 = 0 then 0 else
    restAt 7 (w 6) i.1.1 (j-i.2) h o i.1.2
theorem lead_one (U : ℕ) (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (κ : State q) (hm : population κ 0 + population κ 1 ≤ 7)
    (hj : j < 79) :
    let p := population κ
    bracket (localStep U s 1 κ fun x t =>
      x^k * exactBin U q k j s 6 (fine 1 p x) t)
      (roundedDot (Live.cells (p 0+p 1)) (Live.coeff U s 1 (p 0) (p 1) k)
        (afterOne w j (p 2) (p 3)))
      (slack q 6+p 2+p 3+78*24*2^20+1) := by
  let p := population κ
  let F := exactBin U q k j s 6
  have drop (d) (hd : j < d) (u) : F d u = 0 := exact_nil s 6 d hd u
  apply fine_step U s (r := 1) (by decide) κ k (slack q 6+p 2+p 3) F _
    (by omega) hm (drop _ hj)
  intro i hi
  refine ⟨transfer_le (by decide) _ _ _ _ (transfer_le (by decide) _ _ _ _ ?_) _,?_⟩
  · intro u; exact exact_max s 6 _ _
  by_cases big : j < i.2
  · have eq : F i.2 = (fun _ => (0:ℚ)*0) := funext fun _ => by rw [drop _ big,zero_mul]
    rw [eq,propagate_mul,zero_mul,afterOne,if_pos (Or.inl big)]
    simp [bracket]
    positivity
  have sz := rebuild_load _ hi
  have pop := population_load κ
  simp [load,Fin.sum_univ_four,rebuild] at sz pop
  simp only [afterOne,or_iff_right big]
  unfold rebuild
  split
  next hz =>
    rw [hz]
    exact lead_zero U s hk lq hq hw _ (by omega) _ _ _ (by omega) hj
  next hz => exact lead_suffix U s hk lq hq hw _ (by omega) _ (by omega) _ _ (by omega) hj
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Exchangeability at the two opening draws.
-- Follows CodeWLiveChain.anonymous by PiHiker via matejbester #974.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
open ShrincsGolfCandidate.CodeW.Paired (histogram)
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.EndRule (headed)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q a b k j m i : ℕ}
open PairedRows (draw_eq draw_step)
def suffix1 (U q k j : ℕ) (s : Bool) :=
  PairedRows.draw U q k s 1 (exactBin U q k j s 6)
def shiftTest (U q k j : ℕ) (s : Bool) (d : ℕ) :=
  if j < d then (fun _ : Pop => (0:ℚ)) else suffix1 U q k (j-d) s
def eval (U q k j : ℕ) (s : Bool) :=
  PairedRows.draw U q k s 0 (shiftTest U q k j s)
theorem shift_hist (k : ℕ) (F G : ℕ → Pop → ℚ) (t : ℕ) (h : ∀ i, G i = F (t+i))
    (d i : ℕ) : histogram k G d i = histogram k F d (t+i) := by
  induction d generalizing i with
  | zero => exact h i
  | succ d ih =>
    rw [histogram,histogram]
    simp only [ih,Nat.add_assoc]
theorem shift_eval (U k j a : ℕ) (s : Bool) (v : State q) :
    shiftTest U q k j s a (population v) =
      umean (Sample q 1) (fun d => portion U s 1 v d ^ k *
        exactBin U q k j s 6 (a+fine 1 (population v) (portion U s 1 v d))
          (population (nextState 1 v d))) := by
  rw [shiftTest]
  split
  next big =>
    refine Eq.trans (umean_const (Sample q 1) (0:ℚ)).symm ?_
    exact umean_congr fun d => by rw [exact_nil _ _ _ (by omega),mul_zero]
  next small =>
    rw [suffix1,draw_eq]
    apply umean_congr
    intro x
    have H (b : ℕ) : exactBin U q k (j-a) s 6 b = exactBin U q k j s 6 (a+b) := by
      unfold exactBin
      apply shift_hist
      intro i
      funext p
      exact Feed.shift q k j a i p (Nat.le_of_not_gt small)
    rw [H]
def raw (U k : ℕ) (s : Bool) (j : ℕ) (v : State q) :=
  headed U k s v (Feed.row q k j)
theorem heads_eq (U k j : ℕ) (s : Bool) (v : State q) :
    eval U q k j s (population v) = raw U k s j v := by
  rw [eval,draw_eq,raw,headed]
  apply umean_congr
  intro x
  dsimp only
  rw [shift_eval]
  apply congrArg (_ * ·)
  apply umean_congr
  intro y
  apply congrArg (_ * ·)
  symm
  exact congrFun (shift_hist k (Feed.row q k j) _ _ (fun i => rfl) 5 0) _
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Opening arithmetic with a certified custom terminal law.
-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open PairedRows (draw_eq draw_step)
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}
variable {w : ℕ → Rows}
def before1 (U q k j : ℕ) (s : Pop) :=
  (3*suffix1 U q k j true s + 5*suffix1 U q k j false s)/8
theorem suffix1_upper (U q k j : ℕ) (s : Bool) (p : Pop) :
    suffix1 U q k j s p ≤ 2^196 := by
  rw [suffix1,PairedRows.draw]
  refine le_trans (umean_mono ?_) (umean_const (Sample q 1) ((2 : ℚ)^196)).le
  intro d
  dsimp only
  have B := portion_bounds U s (representative q p) d
  exact le_trans (mul_le_mul_of_nonneg_left (exact_max s 6 _ _) (pow_nonneg B.1 _))
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ B.1 B.2))
theorem suffix1_none {p : Pop} (hp : load p = q) (hj : j < 79)
    (bad : 7 < p 0+p 1 ∨ p 0 = 0) (U k : ℕ) (s : Bool) : suffix1 U q k j s p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  have score79 (d : Sample q 1) : fine 1 (population κ) (portion U s 1 κ d) = 79 := by
    by_cases big : 7 < population κ 0 + population κ 1
    · simp [fine,big]
    have no (a : Slot 1) : ¬ accepts U s 1 κ d a := by
      intro hit
      have := High.opened_all (by decide : (1 : Fin 15).val < 14) (bad.resolve_left big) hit
      change 16 ≤ _ at this
      omega
    have z : portion U s 1 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]
  rw [suffix1,draw_eq]
  refine Eq.trans ?_ (umean_const (Sample q 1) (0:ℚ))
  exact umean_congr fun d => by rw [score79,exact_nil _ _ _ hj,mul_zero]
def oneRow (w : ℕ → Rows) (U q k j : ℕ) (s : Bool) (p : Pop) :=
  localAt ((second U k s).getD (12*p 0+p 1) [])
    (fun i e r => restAt 7 (w 6) i r (p 2) (p 3) e) j
theorem suffix1_ok (s : Bool) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : HeadDigits U k s 1 7 (second U k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (suffix1 U q k j s p) (oneRow w U q k j s p)
      (slack q 6+q+78*24*2^20+1) := by
  obtain ⟨κ,e⟩ := realize p hp
  have step := lead_one U s hk lq hq hw κ (by rw [e]; exact hm) hj
  dsimp only at step
  rw [e] at step
  have key := sparse _ j _ _ (afterOne w j (p 2) (p 3))
    (valid_at (second_valid U k s) (by omega) (hm.trans (by decide)))
    (h _ _ ha (by omega) hm) (by intro i h; simp [afterOne,h])
  have zero (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) :
      afterOne w j (p 2) (p 3) i = 0 := by
    simp only [Retained] at hn
    rw [afterOne]
    split
    · rfl
    next t =>
      have hi : 7 < i.1.1 := by omega
      have z (o e : ℕ) : restAt 7 (w 6) i.1.1 (j-i.2) (p 2) o e = 0 := by
        induction o generalizing e with
        | zero => exact over_cap (by omega) (by decide) hw _ _ _
        | succ o ih => simp [restAt,ih]
      exact z _ _
  rw [key zero] at step
  have eq : suffix1 U q k j s p =
      localStep U s 1 κ (fun x t => x^k * exactBin U q k j s 6 (fine 1 p x) t) := by
    rw [suffix1,← e,draw_step U k s (by decide : (1:Fin 15).val < 14)]
  rw [eq]
  rw [load,Fin.sum_univ_four] at hp
  have one : localAt ((second U k s).getD (12*p 0+p 1) [])
      (fun i t d => afterOne w j (p 2) (p 3) (⟨i,t⟩,j-d)) j = oneRow w U q k j s p := by
    unfold oneRow localAt dots
    apply congrArg (fun x : ℕ => x / 2^176)
    refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
    have hx := valid_at (second_valid U k s) (by omega) (hm.trans (by decide))
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
    rw [mem_range,List.length_map] at hn
    have pos := (hx.2 _ (List.getElem_mem hn)).1
    simp only [List.getD_eq_getElem _ 0 hn]
    have := mem_range.mp he
    simp only [afterOne,childKey] at pos ⊢
    rw [if_neg (by omega),show j-(j-d)=d by omega]
  rw [one] at step
  exact ⟨step.1,step.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by omega)))⟩
def suffixErr := 13*(78*24*2^20 + 30) + 11
theorem mix_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : ∀ s, HeadDigits U k s 1 7 (second U k s)) (p : Pop) (hp : load p = q)
    (ha : 0 < p 0) (hm : p 0+p 1 ≤ 7) (hj : j < 79) :
    bracket (before1 U q k j p) (mixAt q 7 (w 6) (second U k false)
      (second U k true) (p 0) (p 1) (p 2) j) suffixErr := by
  have lane (s) := suffix1_ok s hk lq hq hw (h s) p hp ha hm hj
  have b := mix_error (lane true) (lane false)
  rw [add_comm (3 * oneRow _ _ _ _ _ _ _)] at b
  rw [load,Fin.sum_univ_four] at hp
  rw [mixAt,show q - p 0 - p 1 - p 2 = p 3 by omega]
  exact ⟨b.1,b.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold suffixErr slack; omega)))⟩
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}
variable {w : ℕ → Rows}
def nextBin (w : ℕ → Rows) (U q k j a b h t : ℕ) :=
  if a = 0 then 0 else expandAt q 7 (weights U 2) (weights U 3) (w 6)
    (second U k false) (second U k true) a j t b h
theorem next_zero (w : ℕ → Rows) (U q k j a b h t : ℕ) (bad : 7 < a+b ∨ a = 0) :
    nextBin w U q k j a b h t = 0 := by
  by_cases z : a = 0
  · simp [nextBin,z]
  cases t <;> simp only [nextBin,z,if_false,expandAt,not_le.mpr (bad.resolve_right z)]
theorem next_up (w : ℕ → Rows) (U q k j a b h t : ℕ) :
    nextBin w U q k j a b h (t+1) =
      let y := weights U 2
      let z := weights U 3
      (y * nextBin w U q k j a (b+1) h t + ((3*y+4*z)*nextBin w U q k j a b (h+1) t +
        12*(y+z)*nextBin w U q k j a b h t))/1024 := by
  by_cases bad : 7 < a+b ∨ a = 0
  · simp only [next_zero w _ _ _ _ a b _ _ bad,next_zero w _ _ _ _ a (b+1) _ _ (by omega),
      mul_zero,add_zero,Nat.zero_div]
  · simp only [nextBin,show a ≠ 0 by omega,if_false,expandAt,if_pos (show a+b ≤ 7 by omega)]
def decay (U t : ℕ) : ℚ := rate U ^ t * suffixErr + t
theorem decay_nn (U t : ℕ) : 0 ≤ decay U t := by
  have := (rate_bounds U).1
  unfold decay
  positivity
theorem spread_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hw : Ended q k w) (h : ∀ s, HeadDigits U k s 1 7 (second U k s)) (hj : j < 79)
    (a b e o t : ℕ) (sz : a+b+e+o+t = q) :
    let x := (spread U ^ t) (before1 U q k j) (state4 a b e o)
    let v := nextBin w U q k j a b e t
    (v:ℚ) ≤ x ∧ x ≤ v+decay U t := by
  dsimp only
  induction t generalizing b e o with
  | zero =>
    rw [pow_zero,Module.End.one_apply,decay,pow_zero,one_mul,Nat.cast_zero,add_zero]
    have hp : load (state4 a b e o) = q := by simpa [load,Fin.sum_univ_four,state4] using sz
    by_cases bad : 7 < a+b ∨ a = 0
    · have z := suffix1_none hp hj (show 7 < state4 a b e o 0 + state4 a b e o 1 ∨
          state4 a b e o 0 = 0 from bad) U k
      simp [before1,z,next_zero w _ _ _ _ _ _ _ _ bad]
    · rw [nextBin,if_neg (by omega),expandAt,if_pos (by omega)]
      have base := mix_ok hk lq hq hw h (state4 a b e o) hp (show 0 < a by omega) (show a+b ≤ 7 by omega) hj
      rw [show state4 a b e o 0 = a from rfl,show state4 a b e o 1 = b from rfl,show state4 a b e o 2 = e from rfl] at base
      exact base
  | succ t ih =>
    rw [pow_succ',Module.End.mul_apply,spread_apply,next_up]
    have est := rounding _ _ _ _ _ _ _ (ih (b+1) e o (by omega))
      (ih b (e+1) o (by omega)) (ih b e (o+1) (by omega)) (y := weights U 2) (z := weights U 3)
    refine ⟨est.1,est.2.trans (add_le_add le_rfl ?_)⟩
    change rate U * decay U t + 1 ≤ decay U (t+1)
    rw [decay,decay,pow_succ']
    push_cast
    linarith only [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℚ) t) (rate_bounds U).2]
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open PairedRows (draw_eq draw_step)
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}
theorem first_dot (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (ha : p 0 < 8) (hm : p 0+p 1 ≤ 11) (U k : ℕ) :
    eval U q k j s p = ∑ i ∈ Live.cells (p 0+p 1),
      Live.coeff U s 0 (p 0) (p 1) k i *
        propagate 0 p (shiftTest U q k j s i.2) (rebuild (p 0+p 1) i) := by
  obtain ⟨κ,rfl⟩ := realize p hp
  let F := shiftTest U q k j s
  have eq (x : ℚ) (p : Pop) :
      propagate 0 (population κ) (fun t => x^k * F (fine 0 (population κ) x) t) p =
      if x = 0 then 0 else x^k * propagate 0 (population κ) (F (min 23 (logScore x))) p := by
    rw [propagate_mul]
    by_cases h : x = 0
    · have z : F 79 = (fun _ => (0:ℚ) * 0) := by simp [F,shiftTest,hj]
      rw [if_pos h,show fine 0 (population κ) x = 79 by simp [fine,h],z,propagate_mul,zero_mul,mul_zero]
    · simp [fine,h,not_le.mpr ha,not_lt.mpr hm]
  rw [eval,draw_step U k s (by decide : (0 : Fin 15).val < 14),
    local_rank U s (by decide),rankStep_zero U s (by decide)]
  change rankLaw _ _ _ _ _ (fun x p => propagate 0 (population κ)
    (fun t => x^k * F (fine 0 (population κ) x) t) p) = _
  simp only [eq]
  exact local_dot U s (by decide : (0 : Fin 15).val < 14) κ k
    (fun d => propagate 0 (population κ) (F d))
theorem pushed (s : Bool) (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (U k : ℕ) :
    (outsideOp U ^ t) (eval U q k j s) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff U s 0 a b k i *
        (spread U ^ t) (shiftTest U q k j s i.2) (rebuild (a+b) i) := by
  rw [out_group]
  simp only [spread_sum U t a b,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  rw [first_dot s hj _ hp ha hm U k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
def both (U q k j : ℕ) : Pop → ℚ :=
  (3/8:ℚ) • eval U q k j true + (5/8:ℚ) • eval U q k j false
def tailBin (U q k j : ℕ) (i : Cell) :=
  if j < i.2 then (fun _ : Pop => (0:ℚ)) else before1 U q k (j-i.2)
theorem tail_mix (U q k j : ℕ) (i : Cell) :
    tailBin U q k j i =
      (3/8:ℚ) • shiftTest U q k j true i.2 + (5/8:ℚ) • shiftTest U q k j false i.2 := by
  funext p
  simp only [tailBin,shiftTest,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split
  · ring
  · rw [before1]; ring
theorem pushed_mix (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (ha : a < 8) (hm : a+b ≤ 11) (U k : ℕ) :
    (outsideOp U ^ t) (both U q k j) (state4 a b 0 0) =
      ∑ i ∈ Live.cells (a+b), Live.coeff U false 0 a b k i *
        (spread U ^ t) (tailBin U q k j i) (rebuild (a+b) i) := by
  have e : Live.coeff U true 0 a b k = Live.coeff U false 0 a b k := rfl
  simp only [both,tail_mix,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    pushed _ hj a b t sz ha hm,e,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
theorem initial_skip (s : Bool) (hj : j < 79) (p : Pop) (hp : load p = q)
    (bad : p 0 = 0 ∨ 8 ≤ p 0 ∨ 11 < p 0+p 1) (U k : ℕ) :
    eval U q k j s p = 0 := by
  obtain ⟨κ,rfl⟩ := realize p hp
  have score79 (d : Sample q 0) : fine 0 (population κ) (portion U s 0 κ d) = 79 := by
    by_cases large : 8 ≤ population κ 0 ∨ 11 < population κ 0 + population κ 1
    · exact if_pos (Or.inr large)
    have no (a : Slot 0) : ¬ accepts U s 0 κ d a := by
      intro hit
      have := High.opened_all (by decide : (0 : Fin 15).val < 14) (bad.resolve_right large) hit
      change 16 ≤ _ at this
      omega
    have z : portion U s 0 κ d = 0 := by simp [portion,no,umean]
    simp [fine,z]
  rw [eval,draw_eq]
  refine Eq.trans ?_ (umean_const (Sample q 0) (0:ℚ))
  exact umean_congr fun d => by rw [score79,shiftTest,if_pos hj,mul_zero]
theorem outer_skip (hj : j < 79) (a b t : ℕ) (sz : a+b+t=q)
    (bad : a = 0 ∨ 8 ≤ a ∨ 11 < a+b) (U k : ℕ) :
    (outsideOp U ^ t) (both U q k j) (state4 a b 0 0) = 0 := by
  rw [out_group]
  refine sum_eq_zero fun h hh => ?_
  have hp : load (state4 a b h (t-h)) = q := by
    have := mem_range.mp hh
    simp [load,state4,Fin.sum_univ_four]; omega
  have z (s) := initial_skip s hj _ hp bad U k
  simp [both,z]
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}
variable {w : ℕ → Rows}
def afterZero (w : ℕ → Rows) (U q k j t : ℕ) (i : Cell) :=
  if j < i.2 then 0 else nextBin w U q k (j-i.2) i.1.1 0 i.1.2 t
def startRow (w : ℕ → Rows) (U q k j a b t : ℕ) :=
  localAt ((book k).first.getD (12*a+b) [])
    (fun i e r => expandAt q 7 (weights U 2) (weights U 3) (w 6)
      (second U k false) (second U k true) i r t 0 e) j
theorem first_read (w : ℕ → Rows) (ha : 0 < a) (ha' : a < 8) (hm : a+b ≤ 11)
    (d : HeadDigits U k false 0 11 (book k).first) (q j t : ℕ) :
    roundedDot (Live.cells (a+b)) (Live.coeff U false 0 a b k) (afterZero w U q k j t) =
    startRow w U q k j a b t := by
  have hx := valid_at (first_valid k) ha' hm
  have skip (i : Cell) (hn : ¬Retained (i.1.1,i.1.2)) : afterZero w U q k j t i = 0 := by
    simp only [Retained] at hn
    simp [afterZero,next_zero w _ _ _ _ i.1.1 0 _ _ (by omega)]
  rw [sparse _ j _ _ _ hx (d _ _ ha ha' hm) (by intro i h; simp [afterZero,h]) skip]
  unfold startRow localAt dots
  apply congrArg (fun x : ℕ => x / 2^176)
  refine sum_congr rfl fun n hn => sum_congr rfl fun d he => ?_
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hx
  rw [mem_range,List.length_map] at hn
  have pos := (hx.2 _ (List.getElem_mem hn)).1
  have := mem_range.mp he
  simp only [afterZero,childKey,List.getD_eq_getElem _ 0 hn] at pos ⊢
  rw [if_neg (by omega),show j-(j-d)=d by omega,nextBin,if_neg (by omega)]
def rowError (U t : ℕ) := ⌈decay U t⌉₊ + 78*24*2^20 + 1
theorem start_row_ok (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28) (hj : j < 79)
    (hw : Ended q k w) (d : HeadDigits U k false 0 11 (book k).first)
    (h : ∀ s, HeadDigits U k s 1 7 (second U k s))
    (a b t : ℕ) (sz : a+b+t=q) (ha : a < 8) (hm : a+b ≤ 11) :
    bracket ((outsideOp U ^ t) (both U q k j) (state4 a b 0 0))
      (startRow w U q k j a b t) (rowError U t) := by
  by_cases z : a = 0
  · subst a
    rw [outer_skip hj _ _ _ sz (Or.inl rfl)]
    rw [startRow,mul_zero,zero_add,no_first b k (by omega)]
    simp [localAt,dots,bracket]
  rw [pushed_mix hj _ _ _ sz ha hm,← first_read w (by omega) ha hm d]
  obtain ⟨κ,e⟩ := Axis.state_exists a b
  have hb := coeff_bounds U false (by decide : (0 : Fin 15).val < 14) κ k
  rw [e] at hb
  let val (i : Cell) := (spread U ^ t) (tailBin U q k j i) (rebuild (a+b) i)
  have bound (i : Cell) (_ : i ∈ Live.cells (a+b)) : val i ≤ 2^196 := by
    apply spread_le
    intro p
    rw [tailBin]
    split
    · norm_num
    · rw [before1]
      linarith only [suffix1_upper U q k (j-i.2) true p,
        suffix1_upper U q k (j-i.2) false p]
  have est (i : Cell) (hi : i ∈ Live.cells (a+b)) :
      bracket (val i) (afterZero w U q k j t i) ⌈decay U t⌉₊ := by
    unfold val
    rw [afterZero,tailBin]
    split
    · change bracket ((spread U ^ t) 0 _) 0 _
      rw [map_zero]
      simp [bracket]
    next le =>
      have sz' := rebuild_load _ hi
      simp only [load,Fin.sum_univ_four] at sz'
      have r := spread_ok hk lq hq hw h (show j-i.2 < 79 by omega) i.1.1 0 i.1.2
        (a+b-i.1.1-i.1.2) t (by
          change i.1.1 + 0 + i.1.2 + (a+b-i.1.1-i.1.2) = a+b at sz'
          omega)
      exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.le_ceil _))⟩
  have r := dot_error (Live.cells (a+b)) (Live.coeff U false 0 a b k) val _ _ hb.1 hb.2 bound est
  have := cells_bound hm
  exact ⟨r.1,r.2.trans (add_le_add le_rfl (Nat.cast_le.mpr (by unfold rowError; omega)))⟩
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Opening arithmetic with a certified custom terminal law.
-- 2026-12-18, Kasimir. Adapted from CodeWLiveFits by PiHiker via
-- matejbester #974. Use the paired table and the certified score distribution.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset Function ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (slack)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {U q a b k j m i : ℕ}
variable {w : ℕ → Rows}
def charge (U q m : ℕ) : ℚ := q.choose m * shareIn U ^ m * rowError U (q-m)
theorem charge_nn (U q m : ℕ) : 0 ≤ charge U q m := by
  have := (share_bounds U).1
  unfold charge
  positivity
theorem total_charge (U q : ℕ) (hq : q ≤ 28) :
    ∑ m ∈ range (q+1), charge U q m + (min q 11 : ℕ) ≤ (Clip.err:ℚ) := by
  obtain ⟨pos,lim,comb⟩ := share_bounds U
  let c : ℚ := 78*24*2^20 + 30
  have bound (m : ℕ) (_hm : m ∈ range (q+1)) :
      charge U q m ≤
      shareIn U ^ m * rate U ^ (q-m) * q.choose m * suffixErr +
        shareIn U ^ m * (1:ℚ) ^ (q-m) * q.choose m * c := by
    have r : (rowError U (q-m) : ℚ) ≤ rate U ^ (q-m) * suffixErr + c := by
      have hh := Nat.ceil_lt_add_one (decay_nn U (q-m))
      have h : ((q-m : ℕ):ℚ) ≤ 28 := by exact_mod_cast (show q-m ≤ 28 by omega)
      unfold rowError
      push_cast
      unfold decay at hh ⊢
      unfold c
      linarith only [hh,h]
    unfold charge
    refine le_trans (mul_le_mul_of_nonneg_left r (by positivity)) ?_
    rw [one_pow]
    exact le_of_eq (by ring)
  have factor : (shareIn U + 1)^q ≤ 6 := by
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (add_le_add lim (le_refl 1)) q) ?_
    exact le_trans (pow_le_pow_right₀ (by norm_num) hq) (by norm_num)
  refine le_trans (add_le_add (sum_le_sum bound) le_rfl) ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,← add_pow,← add_pow,comb,one_pow]
  have low : (↑(min q 11):ℚ) ≤ 11 := by exact_mod_cast min_le_right q 11
  refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right factor
    (by unfold c; positivity))) low) ?_
  norm_num [c,suffixErr,Clip.err]
def exactGroup (U q k j m : ℕ) :=
  (q.choose m : ℚ) * ∑ a ∈ range (m+1), drawWeight m (weights U 0) (weights U 1) a *
    (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0)
def groupBin (w : ℕ → Rows) (U q k j m : ℕ) := startAt q 7 (weights U 0) (weights U 1) (weights U 2)
  (weights U 3) (w 6) (book k).first (second U k false) (second U k true) m j
def normBin (w : ℕ → Rows) (U q k j m : ℕ) := groupBin w U q k j m / 2^(6*m)
theorem group_eq (w : ℕ → Rows) (U q k j m : ℕ) :
    (↑(groupBin w U q k j m):ℚ) / (↑(2^(6*m):ℕ):ℚ) =
      (q.choose m:ℚ) * ∑ a ∈ range (min m 7 + 1),
        drawWeight m (weights U 0) (weights U 1) a * startRow w U q k j a (m-a) (q-m) := by
  rw [groupBin,startAt,Nat.cast_sum,sum_div,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show (2:ℕ)^(6*m) = 64^m by rw [pow_mul]; rfl]
  unfold drawWeight startRow
  push_cast
  ring
theorem group_skip (U k : ℕ) (hj : j < 79) (hm : m ≤ q) (bad : m = 0 ∨ 11 < m) :
    exactGroup U q k j m = 0 := by
  unfold exactGroup
  refine mul_eq_zero_of_right _ (sum_eq_zero fun a ha => ?_)
  have := mem_range.mp ha
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]
theorem group_short (U k : ℕ) (hj : j < 79) (hm : m ≤ q) :
    exactGroup U q k j m =
    (q.choose m : ℚ) * ∑ a ∈ range (min m 7+1), drawWeight m (weights U 0) (weights U 1) a *
      (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0) := by
  unfold exactGroup
  congr 1
  symm
  apply sum_subset (range_mono (by omega))
  intro a ha hn
  simp only [mem_range] at ha hn
  rw [outer_skip hj _ _ _ (by omega) (by omega),mul_zero]
theorem group_ok (hw : Ended q k w) (h : Heads U k) (hk : k ≤ 2) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hj : j < 79) (hm : m ≤ q) (sm : m ≤ 11) :
    let v := normBin w U q k j m
    let x := exactGroup U q k j m
    (v:ℚ) ≤ x ∧ x ≤ v + (charge U q m + 1) := by
  let W := drawWeight m (weights U 0) (weights U 1)
  let f (a : ℕ) := (outsideOp U ^ (q-m)) (both U q k j) (state4 a (m-a) 0 0)
  let g (a : ℕ) := startRow w U q k j a (m-a) (q-m)
  let S := range (min m 7+1)
  have wp (a) : 0 ≤ W a := by unfold W drawWeight; positivity
  have est (a) (ha : a ∈ S) : bracket (f a) (g a) (rowError U (q-m)) := by
    have := mem_range.mp ha
    exact start_row_ok hk lq hq hj hw h.first h.later _ _ _ (by omega) (by omega) (by omega)
  have Z := floor_bracket (↑(groupBin w U q k j m) / (↑(2^(6*m):ℕ):ℚ)) (by positivity)
  rw [Nat.floor_div_eq_div,group_eq] at Z
  dsimp only
  rw [group_short U k hj hm]
  constructor
  · exact Z.1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (est a ha).1 (wp a)) (by positivity))
  · have total : ∑ a ∈ S, W a ≤ shareIn U ^ m := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (show S ⊆ range (m+1) from range_mono (by omega)) (fun a _ _ => wp a)) ?_
      exact (draw_total _ _ _).le
    have b : ∑ a ∈ S, W a * f a ≤
        (∑ a ∈ S, W a * (g a : ℚ)) + shareIn U ^ m * rowError U (q-m) := by
      refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (est a ha).2 (wp a)).trans ?_
      simp only [mul_add,sum_add_distrib,← sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right total (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℚ) (q.choose m))) ?_
    rw [mul_add,← mul_assoc,add_comm (charge U q m) 1,← add_assoc,charge]
    have z := Z.2
    rw [Nat.cast_one] at z
    exact add_le_add z le_rfl
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Apply the visitor conditioning of Line.visitors
-- The seed expansion follows CodeWLiveFits by PiHiker via matejbester #974.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.CodeW.Mean (clsN)
open ShrincsGolfCandidate.CodeW.Paired.Line (visitorEquiv beginAt residue tag)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j m : ℕ}
def priced (U q k j : ℕ) :=
  umean (Fin U) fun u => umean (Fin q → Fin 64) fun V =>
    raw U k (tag u.val) j (beginAt u V)
theorem visitor_price (h : m * U = 64) (hu : Lane.Route U) [NeZero U]
    (q k j : ℕ) (b : Fin U) (s : Bool) :
    umean (Fin q → Fin 64) (fun v => raw U k s j (beginAt b v)) =
      seed U (eval U q k j s) q 0 := by
  let _ : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; omega⟩⟩
  rw [← umean_equiv (visitorEquiv q h),umean_prod]
  refine Eq.trans ?_ (umean_const (Fin q → Fin m) _)
  apply umean_congr
  intro a
  rw [← seed_eq hu]
  simp only [zero_add,heads_eq]
  refine Eq.trans ?_ (start_cond hu (raw U k s j (q:=q)) b)
  apply umean_congr
  intro v
  apply congrArg (raw U k s j)
  funext i
  exact congrArg (fun w => clsN 0 w b.val) (residue h (a i) (v i))
theorem total_seed (hu : Lane.Route U) (q k j : ℕ) :
    priced U q k j = seed U (both U q k j) q 0 := by
  let _ : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  have e : (3 * seed U (eval U q k j true) q 0 +
      5 * seed U (eval U q k j false) q 0)/8 = seed U (both U q k j) q 0 := by
    simp only [all_draws,both,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [priced,← e,← lane_mean hu]
  apply umean_congr
  intro b
  rw [visitor_price h hu]
  unfold tag
  split_ifs with h0 <;> simp [h0]
theorem bucket_group (hu : Lane.Route U) (q k j : ℕ) (hj : j < 79) :
    priced U q k j =
    ∑ i ∈ range (min q 11), exactGroup U q k j (i+1) := by
  rw [total_seed hu,grouped]
  change ∑ m ∈ range (q+1), exactGroup U q k j m = _
  rw [sum_range_succ',group_skip _ _ hj (Nat.zero_le q) (.inl rfl),add_zero]
  symm
  apply sum_subset (range_mono (min_le_left _ _))
  intro i hi hn
  simp only [mem_range] at hi hn
  exact group_skip _ _ hj (by omega) (by omega)
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Apply the opening error allowance to the paired
-- PiHiker via matejbester #974, before reducing any output modulo a word.
namespace Pair54.Row.Live.Radix.Replay
variable [Feed]
open Flow Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k j : ℕ} {w : ℕ → Rows}
def digits (w : ℕ → Rows) (U q k j : ℕ) :=
  ∑ i ∈ range (min q 11), normBin w U q k j (i+1)
theorem limits [NeZero U] (hu : Lane.Route U) (hw : Ended q k w) (h : Heads U k)
    (hk : k = 1 ∨ k = 2) (lq : 2 ≤ q) (hq : q ≤ 28) (j : Fin 79) :
    bracket (priced U q k j.val) (digits w U q k j.val) Clip.err := by
  let S := range (min q 11)
  have est (i) (hi : i ∈ S) :=
    group_ok hw h (show k ≤ 2 by omega) lq hq j.isLt
      (show i+1 ≤ q by have := mem_range.mp hi; omega)
      (show i+1 ≤ 11 by have := mem_range.mp hi; omega)
  rw [bucket_group hu _ _ _ j.isLt,digits]
  constructor
  · rw [Nat.cast_sum]
    exact sum_le_sum fun i hi => (est i hi).1
  refine (sum_le_sum fun i hi => (est i hi).2).trans ?_
  rw [sum_add_distrib,← Nat.cast_sum]
  apply add_le_add le_rfl
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine le_trans (add_le_add ?_ le_rfl) (total_charge U q hq)
  rw [sum_range_succ']
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left _ _))
    (fun _ _ _ => charge_nn _ _ _)) (le_add_of_nonneg_right (charge_nn _ _ _))
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Apply the two certified integer columns to
namespace Pair54.Row.Live.Radix.Replay
open ShrincsGolfCandidate.CodeW
open Paired.Line.Late (EndRule units scope prob net)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {e : Bool} (r : ∀ q, EndRule q e) {q k U n d : ℕ}
def finished (q k : ℕ) (w : ℕ → Flow.Rows) := @Ended (EndRule.rows r) q k w
def column (U q k : ℕ) (w : ℕ → Flow.Rows) (j : Fin 79) : ℕ :=
  64 * digits w U q k j.val
theorem measured_column [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hr : (r q).Invariant) (hk : k = 1 ∨ k = 2) (heads : Heads U k)
    {w : ℕ → Flow.Rows} (hw : finished r q k w) (j : Fin 79) :
    bracket (2^190 * umean (Paired.Line.World U q) (fun z =>
      (r q).paidNow U k j (Paired.Line.Late.info z))) (digits w U q k j.val) Clip.err := by
  letI : Feed := EndRule.rows r
  rw [← EndRule.standard hr hk]
  exact limits hu hw heads hk lq hq j
theorem give_first {m E : ℕ} {a : ℚ} (h : bracket (2^190 * a) m E) :
    a ≤ (↑(64*m:ℕ) + ↑(64*E:ℕ)) / 2^196 := by
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith only [h.2]
theorem give_second {m E : ℕ} {a : ℚ} (h : bracket (2^190 * a) m E) :
    (↑(64*m:ℕ):ℚ)/2^196 ≤ a := by
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [h.1]
theorem pay [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hr : (r q).Invariant) (one : Heads U 1) (two : Heads U 2)
    {w v : ℕ → Flow.Rows} (hw : finished r q 1 w) (hv : finished r q 2 v)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (n:ℚ)/d) :
    (↑(units n d (64 * Clip.err) (column U q 1 w) (column U q 2 v)):ℚ)/2^196 ≤
      PathClip.moment (scope U q e) prob (net t) := by
  let a := ((r q).plan U).certify hu (64 * Clip.err) (column U q 1 w) (column U q 2 v)
    (fun j => by
      rw [EndRule.price_first]
      exact give_first (measured_column r hu lq hq hr (Or.inl rfl) one hw j))
    (fun j => by
      rw [EndRule.price_second]
      exact give_second (measured_column r hu lq hq hr (Or.inr rfl) two hv j))
  exact (a.refund hd hp).trans (a.bound ht)
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. One small terminal matrix for each power
-- supplies the last-leaf credit on every load and all three routes.
namespace Pair54.Row.Live.Radix.Replay
open Finset ShrincsGolfCandidate.CodeW
open Paired.Line.Late (finalRule finalInvariant units scope prob net)
open Paired.Line.Late.Rear (Matrix Certified finish_first)
open High.Cache.Paired.Face (Passage)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q k U n d : ℕ}
structure LateGrid (A : Matrix) (q k : ℕ) (w : ℕ → Flow.Rows) : Prop where
  starts : Paired.Line.Late.Rear.Starts A q k (w 1)
  steps : ∀ i ∈ Icc 1 5, Passage q k (w i) (w (i+1))
  shape : ∃ f, w 6 = Flow.cells q 7 f
theorem completed {A : Matrix} {g : ℕ → ℕ} {w : ℕ → Flow.Rows}
    (h : Certified g k A) (v : LateGrid A q k w) :
    finished (fun i => finalRule i g) q k w := by
  letI : Feed := Paired.Line.Late.EndRule.rows (fun i => finalRule i g)
  exact ⟨five (finish_first h v.starts) v.steps,v.shape⟩
def lateUnits (U q n d : ℕ) (w v : ℕ → Flow.Rows) :=
  units n d (64 * Clip.err) (column U q 1 w) (column U q 2 v)
theorem final_bound [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (one : Heads U 1) (two : Heads U 2)
    {g : ℕ → ℕ} {A B : Matrix} (ha : Certified g 1 A) (hb : Certified g 2 B)
    {w v : ℕ → Flow.Rows} (hw : LateGrid A q 1 w) (hv : LateGrid B q 2 v)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (n:ℚ)/d)
    {z : ℕ} (h : z ≤ lateUnits U q n d w v) :
    (z:ℚ)/2^196 ≤ PathClip.moment (scope U q false) prob (net t) := by
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ?_
  exact pay (fun i => finalRule i g) hu lq hq (finalInvariant q g) one two
    (completed ha hw) (completed hb hv) ht hd hp
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Apply the signed first differences from
-- CodeWLiveHalf.evaluate (PiHiker via matejbester #974) to S1.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row Pair54.Row.Live.End Pair54.Local11.End15
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
proof_archive 1186 "lVOxbtswFNz9FTcFUqMqtlMvDjy0QAEjKIyiHgNXoCXKpi2TqkQlsYtuRdBuXbp0LtCle/d8ir+kj6Sl2HFQoAZk4JHH4727x4Sn0EKu4QkssEQf28/fffQHLSBWMoE3YjqcZhwCnTZOTlDXC3TO9+slum0fnmZTWCof7VZC7HOhx9XqiN+sly8dFKcQqaHffv1JK3rOJXpU8qzkO5ZclUKLaw6P7XG8ZaLovQjfqZvwDW2Gr2US5llVImXmKIOX57Y9v5bRObd0ks+YobPK/o9RyiNGEqwKvrLrEf9AdNbSAfTIcE7XZGZaSX6rXb9UTtdRzEpeYkhoYRs3/X/5Rfu2OLfF0hbdNp24/4PiBleGOXilVBaaeOi2SGgeiDQih+BN1yjFKseVRTAH0EXFg11MVAfDsENfd/ffnfgB0ZufHtVEw4ByNK0QFhYLh3VC5oySuCTl978970n1/oF839kAzSqt7GVO5dPN/Ev7ZUAih5PG8lLMJE+i8jBHe4XXzIzb+OHj+UHwjBIad8zuLqNKpipLHmZtHzzuEIDlebYGv2ZZxTR3XgipC9XkiiYkUjuxC/yWxXon1ExEDW3ODi/MU9MFS0SshZJHvDRqmC8wf7jAzV5g35CJqQZMLlCkWeNOQfJVlBZqhY8MG+fPJ3hm6PbcGTyy5RSb2sRYldoivE3fWHjmdXs9PKO4u+33zG+si+dMzriz8wyPQANELad7e/dtL7JgaKOlh6AjliQBfbQ8pZchY55FGU/1pPUX"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Six positive leaf counts with a single denominator.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
proof_archive 1270 "jZS9jtNAEMf7PMWUCQngXe9u7IhQcS1CUJ4OyxevzyNsb7A3yUWiREi0SNdQ8w70PEqehFnna89Kkcqe/8785mPHznQOBdr2Q4oZzGD3/Ql2P3655wDgGzCYvwUZqc7gzuBhMOUB550SdsfTgEeMx0Lu3YQTo2lMfowFkYoP4dLpjImpCiLGJAs5Z3K6P1PdWRgFIpYxE5GIlJBRrMQ+T+KOg0FGxd6nrf6YWg1D3Nc7gtn83ALCC2ABDz4P1UscdRENeb/T9aE7cuZSHr3UwBbaNLqCJUUnptbktjQtWlxr1z3U+iF1xqdVRfb4nIk51P0WMr3ATMP4i25qXT7n2Y3xebzH4z6PX8MrGv2swrBHDH1ieAUxN6vGB4oeUPhAcQ3QUTyg7AGlD5RXAFt89Hmqx1M+T13BS8vS251h6W4ogDeAZBROR9j9/AOK9op2D2BhWkvaHIan1dtH/x69Pq2Wy0reRUoV3vjlYq9c9MvFUyAA1lY367RMFpSlBezEf39BP6YLe9rOCyrt2CXVbcoF3d33JZnKuyDT7EltNnBLnaJJ8sZUcDM5DmJy6P+OnFqslmDqcgu371P7irqwSbUqJydjaTZnw+T0endgZ7hO9NfEPTDPac7b4/zQbkd920UtTL1OyqJ1vwVHaAuzgaGadVc6Bxx3X7/bBFPR8CeUO0mzrEuI9cPgPw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Group equal masked labels before the rank sum.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {A : Type}
proof_archive 2284 "nVW9jttGEO71FFNybYLwnZEUShTgHMe4IqkCxIUgEPwZiiuRS5q7lCjY6Qzj3MWGjZRukydIn7yJniQzyz/xTpcYLiSSy/n55ptvhjEmsEe5Tg3GP9c5OI2GOfwotQHnCv75HY6vPwoBTkKnV3B8894ewHwxA7b18qCEpFZQwuI7KL1LeAAJXS+Ep+t8FlP0II6f2wSwfIqRjIMwwx9ewNWK/DkoBVd0bcPezmwz3jqjzK9gueKES6dxlVjZE6d2czGfZ3wuE2hgATWYFJV981DZd5hp7C1HYA0oyGZkW1SYj4D9YvsZmD+XMQIJU6qnABotiLoF3TGFDTycGFMSCriA8EBxpIrryMiCnWAvTWoJUNLWrmVewvLE1x3ytERFhdLUrwxkSvYWVhGaQCo4fvqDqDl++pMzlfZNGuwQrsHZdWVvh7IPZ8tuy7xTqrNzt0T5oatx+yCB3a0KD0OFd0tY2ajhwY8CjRpSymz7a4///gt0HRKOpstt3QuVHWA5lO7KxDdVje410+HndbbqrIsc18EQ6B5XhWtIyVemUzcWeFTkZYVan9HKeYruiNxOEw1TUmRxRcqx82SbOUqEZsrOVyZI+4NW+9znpfqlwhwq6jX5ZUqskuw+wUVpoNZ43zj0tY5AMtEC8a13tT9pD5U+tOWMcIIwrHAH39chMmoquaOiu9gW5oHeYgyOHoe6vRtpcjbDkuJu0YbRnkFtnkgDm3bPNHRjF0wUlI9h04qD8/5X3HkPjRdqh4OIh0cunDxdTJ4uxSC8IDJPCmq+g6Bvb1EbeKKxgU+HqC0ljRKKYYXvuWeOBaxbEW74ZO9deGs0T+npkXD33qUQE/kRAh9fTABYidns/6eyHj45tw0+3ryD2qXbAYgJKk4v10Q0Qs0D1ImPZXASxD0ZBvf45jeokMSJMaPDtqCGCxpjN8J+O06G/nRtdu4uk8kk+fRzn9XK6t3jZD51YZxFbpD2o6KoYqkCg/CSc3Sy+RWclPn5Jchk/BNZghNjaeiMCkdh2XFqMnhGe/jyq6+JxJRdN/AtPO7pGyRwhxRuVSc74vwD/9+8hT7DhLE2CNc92acnap7ZVdht/rmNdTOJlWPuJzIzWHnEOH82+KTikbYH6cZN6StiMWND7aFxSfwi8ZPAfn9pxTMS2qtlQdlX33RWCtkoM319fljUKm7Hwt8xc0AQrgWthppgpRshum3sqML49LPpr8VsXObLFrhLG+Jf"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Each masked coordinate either caps a rank or rules out its branch.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
open ShrincsGolfCandidate.CodeW
variable {e s t : ℕ}
proof_archive 1733 "hVTNjtMwEL7vU8zR3o2iNiugqigSP0J7AI5c0DZyk0njrvND7JQWxI3DvgDPwp1H2SdhbKdt0u2WQyvHM/PNNz+fU8wgUbJ+J5fSANtADSuYwsOv3xymswsAmcEGZpCI+posJseyO5MNlUbrIJYNWOuIop3H/o6trsb8cL/xIaNdbIdEtqrBwhGJk6ppMCEuuSYin4WS6Ueh74ClWBu60xyQA2vJ+F6WED17Tl891iy3xxW8hGsqgTJBv8CCoDAFDcyIZonGXyO0HFbcFe9qfW3c+djJ+vR4TGew2FKGxTZOhEYNucv8cH8POyey/v0DuVgj3Fh/VmARZ1IZbMKihpyHkaPYfIMve5qBzOISl+TcMdbUlapJZSkMAsG2kK+4jWdlZWL60bkhMB44MABfpsWpKw03gStp95nfelaPclojO5vQJjmAWY4Eltodai1VKv9NVSluF2lLH2/bBbrppIOdalCk1GGmcI0KCu5Is4KmyQ6j2oRjmsGI9++2dEdo8/kcUlor/lRk5GLHR7HRIHp8Jjqi6OhRdNSLjija1q1ksTgqEFg0n0z4nDGSQU37NPLLP+6Wn1+9uNyZ0iOTB02lV8BT/Rx2k7EPUpuwEeUSYUJTEjVkbWnxX7m5FGCjLcdLz5eOPNRtcRBea2L8Cj8yD/xzkLoG1Wltws+r0vczNyc9DIfM6XbdV24nUMeSJVTeKWnyzmSGpgzWZKrDtVCg3P/Ma4nWSzs8UWu7Q1RAj2eP0ONH4ESCncq1JMFVpdqSaloTWEaBS2UFoYO6UhhQXZZI/B2bKvgkTLipGv+xf4j2D5yTVUzs2GJL70UiUyRtnfAYDzyeBIrOABnq+nGqE0DebfxfoEGq2/0a2eWyezRcmWm3dP05ganuaO/dZOpgdLLJNipwfoESpe8tbkwss2zQ59uLfw=="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. When first branches differ, opposite ranks have one relevant bit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
open ShrincsGolfCandidate.CodeW
proof_archive 1841 "rVTNbtNAEL7nKea4K0zqpgGFtOVQKOoBOHKpEmtjr+Mttndlr/PDj8QBIbjDuRcOIPUp+ih5EmZ3bddp+JGASI7XO9/M7Mz3zUY8hoyVL59yFgMpYQyb918ovh5VMw7jYyAihrKvealPhAYfdMJzfPG05PDA8z2f9nBLFjwDfKTm8Fq5KG+BJLgawubTV1AUyKqJTi7aVWKWPhzBBSbtAf7CVKjHYo7JVqDgAo4hZOoAF3iY2RohCVtwOEO36ys2L8CYfEQ2ZoAqj2UaARrtZ7GE8+dM91/xQgaRWEzsro2CFcJgSg7uYnZzSjIcu/LbWDUwQyCiLGjgzCAzPmc1iK9YqMFkUXIZpDwwr0LMEw0EoREPRcTrSgcUst6NEzFeeCx0KYHwvi5YXkJCrSPuCS0WQq8p7ee81xbXdgm3SpUKHYi4hKPDhxCLotTwBoo4xf9Q5hgwEqEWMm+ZYjow3fg1VckIPxUedkThtbZ9MjB7bIJFjeEFS0X0DJUDJOJKJyVoChxdKzQ+ETkM7t3fpZQYrfEIcKVZMefabXOoKPgUM/qG7224laam/X1r3lIBw1xOA/6NBiBMWD7n4O+NMJjaGx22VFmnWUc6+7tu11f+3tA6Dm85Gs397vyNVH3YfPiMcXRnbMbHrnfGvwxCKYtI5AynBZtZdTSCNDsBmK1SZArOXXsn1DBtNmSeruG8bZInYisdZhY5n8Nsso0885ouGsNsHYSs5CXEWE33hEY7LmHsmTImrVrCSgepXPLC6IWDvtGMqlUyRN7NiJxImdaDbu4P+rd6qTRO3ApIaC6hn/TaKAU5qoevhXfUYgE7N8bm4zsQdb6hB6K/YClMp1MTzH3dqb1qOnru+sAMnnnKRC4xcuOhEB0XMsPYm8tvykvU5vL7pEnYmag2aqOnLpFYo9cMZGJ5tyhqpeHVl2oCAYq1o5OuYdA1bPNWKeV4+zNn64a1WyysgWAB1Fbs9tb2av5P/bXOp7vOpMbT7QD/So8DuYpaoIOd3mKxQ1ImchzaLJv0fgA="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Compute each paired average from a compressed list of two costs.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
theorem eight (f : ℕ → ℕ) :
    ((List.range 8).map f).sum = ∑ i : Fin 8, f i.val := by
  have E (n : ℕ) : (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ih, List.range_succ, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
  rw [← E,Fin.sum_univ_eq_sum_range]
variable {s t : ℕ} {h : Job}
proof_archive 2096 "rVXNitswEL7nKeZoLyY0gZaysIX+bMtCFwpLeympkS05Fuu/tWQnhj2WPfRUCqX3vkrfJE/SGUl2lGy79FDnEGl+v280I+lc1K0ogctWpDoWNxCUcAov6roIIShw+VpW8BTXucLNB1ZIfsnUNQRcNBplKoR8vghngF+Q6z/aaLJZYowOehdx+fhJCKfGy6aGEoK0SwQoCDRr10K/kmupKTh0YeiU+li5hB6VxbxnBZyZcAD1phLtu1amAoPm8AgKH60HysA5g2RAx3YDHy2SSMh1rqPd3VcbKV63kmMkioN+qDLiNyiNkIoeGjFXXRk3bc1j2q0wHGuaYgASp3W1bqHNCpSidVtDAzGuC6EvsBjvK3nTCQioKIHMQLe4O7N/OhcVLEAUSsASaSJWWWWivaiUZlUqnmOtfP9FGDomaWfOssRcI+hClgnKDiB3xpnwEj6WJK3o4UqLhlLtPn+HXz/ob9Rcyi0p3kqF52DMrD6ccZFBWpeJrMRLPCfExZEbqcZDJzEyGKNjysAdfMaIH1nxyIkMeyM5DF0rfRB6q2CgtrSIKMWIiFJZuJhpq+ZZwfQlayDrKtjC2TP0m5duP9A+OIDPYYt9N8wX0Xa+PBmweWfaTYqPJa6v/xVOkI3kd3ffrL1t/41pN8GvunIPwhBFEBQwhMy1tm+KqmAi4ysGpzCssvu8YAhtK5m2lxXvUi3rigJupM5RdguVLMjbNu0tUq4UdhJayBzlBkvOegHnEPR/K78bxiOC/cNVb1zVG1f1PXf6UAonB/H6B7maaB5Z+vaE+5EvfRNnJcsGPno5VpOFKcMN+omxCPQZh7rCafe9IqoJcaX5V3bnbgMVlV0RM87tv1J1ugKmMeruy88pLE2xsLm9DH5/RPfSuSb3UhIAvIpExY8AuTwTLt9oxGlQndOZj8AI1Hkk89U4lU0rlBIcAoHl53h363EYvPEb7e61N+0blmp8ba6RPl3OvgQvw9DOf2Muc9NrGBXNGCRTIkpx2BPTXNAQfwKGTYNjjKtkmmIT0Yzv/37jfGjGw4H3qkVvGj1d9tkyvuRlGz0p8CAefLZMBtfSXm+YPNE+zbREmtHRrRW5OtOD4A9N5L3I9IDE+LPPh4G1mv0G"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Expand the two simultaneous powers over a split
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
proof_archive 1412 "nVTLbpwwFN3PV9ylyZCRMsuRptJs2lkkVRVlNxqQATMBYUwNJqCqu6rKtpWqflD/ZL4k1+blJlWowgLbh/s+x0QshiDJBQdCIYANnL/9coDsux2cv/98bXVgs10AnB9/QILvR5A0PzEMtbxyXAOnNhxoGO3xIXQV3gtRMnS8gGA4pA6e9oilaHGZYCXBZeosqnsmJONdpT6radaV20ALCuqh7I2JTZpl63gUAxG1rB0vgG3fonYhscpNfAklbN9B4+kClJdq+9aTuNRe6ejOIGgxoHyAA40ivxAP7rCacMf+Y6m4z1Wmj7QoshY0EIr8JEHGGaJJXkmBOf3eAY19tJlzSI1DmfACRI5Wh4+0WoW0rPwkMrmT/LSgQSBZDZ9oIu+Y5Lpqzc+f33pZRMguF5zl1a4CwkZ6P+CO/MWj3gxB0EAPaGMxLFmkQhYBAz0+pQeHQZSzugLPMNid1nhKTdY6oTcmcanzxmCL6xpuZ/KbnBNnzygbO2JwbfCLCYoxNpo9UwzyBl92mPSuLdhXOLzHCeMOdkdb9p16tPR3c8K3LkDnpbXeuLbO9tCgil6TXu+DhgM6qU7lsciiztnSWSg4/3+h2R6Wjkb9jUNqfdqwtzFl2p/kYXpsdHcDFhv6WoS6mw8EwzaonCW5hRbX/q526LpH13hv9fQsHQ3FmaL6MVld9fl89tmdfhPuyL87RXIHtRxfDnp+sPNXNhqrevmH+BcNTw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Separate the two halves of the leaf-four masked table.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {s t : ℕ} {h : Job}
proof_archive 1490 "rVRNb9NAEL3nV7yjt7GiEhmEIgVUQCgHijggLlWwNvHEXuEv1msn5VihqseCxG/hzk/JL2F27aROVFSBkCJn7Zl57+3M241ohbXK4zMDL8MEL4oiFfA2vHxZL4iXFSJ+2X79ITCZDoDtzTeU/LyBlnlMCHwsa4MMG0aQ1ac3JFeoBOcEOEGqsgW8aFgKBIOoI7Og5g7Wq9sVttffOyK8k0q/J521nF4ncSXTiuAtWRkq1MKi+F3M6Po4JAYmoUJThkhpWprgYI9JxesPMlXROctmkVQa/sbSk9EjwazMm5h7c4zNGTvlDSe8VjnGj5+wblfVknFHdmo8I3VM5pWKlbHgLE90QXMcHKPhYICpg8JuOA+AGZxieJz7B+yK0SdTLC6ZQa9x0cr1ScWJ8Xkro6rOwjpXTUifQ7tu5+yt6pyHOn3mhLUj//cN9tzBS+E70Cop1niKKYJhwPqgV6m/FxDKaDfr7m9uN0ArlROWRR7rMx1vr67wVpoR5+J5yD9O+fUTsizTS1gol2iBHaHKjS5YQFK2/CorUeScemFBvpAuHCtvNkyLNWn2D3VyRpktE9yEEOySZv5XTIlsCDM7hiNAF7VTYV6GyDLuU+kE1GXJAmY9MbOWnN0+3xt9kVIeBf/H3BKL/cl3FY2S50VGuanckO0sbY47nbBH+lR0L8a6THQmdpqQsEWDvpAen2PqWXJ7fcsvodxQ5btq293edDRF9ZIiNqizgo3e3/i27TXCBzIal7Gj3t0W7XXDErlTfNL9fsxdN/uQVUAbyae+70SPDXHCruj6vQu57x8hbQscGu+j4wruIMX9VYuDKqfisOg3"
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Express both translated sibling requirements
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ}
proof_archive 824 "fZKxbtswFEX3fMUdRUAQ2i0w4ABZ2gwFMmUKYkOyH00KFkWQtONuHYLAc5DOWZsv6N5P0Zf0kZQRBwkMcBDJy3vPe09LkjBESxQOE3zTBucChc/fngKGh98Ck+kZWFGbFfF9JfU6kEMhNwYW0wsUFrPZDK7a1muBYb+Hrxp9Y3Rv4HUjzoKi3lGHpXa0CHOvA/nTkcV2vFxieHzC9w35gOA2xDQMwzjD/henx7BUgIMv4YlM5tKJawstqq8ZyzLZ43N6C8THbSYt02aXN7pB+8FmTbW8lpyQ/ARrJ1M0P9lq0RvPUIvQO979+wttgutxxd6qTVHuHrde9fcn7KbHxF5pGa4NjdflFxELGEuQru/g5LqMDZxrKe9SRg61UDZt+ybU3Ljh5Y8ulR5eXiPuFWz0QNFRN88DrDrroiqepNmmA1tp/yOU8XAc4UHXloqXZUNeIkXRrl6EnMSzqmgXkBLfN+MTMpWNItk7oI/Kt9SD+A3rZMXFoUncyi1aEfVFnoyIUlseFw4Vn41+R2XxhFfu0q3iv5gamOv7Dw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Express both translated sibling requirements
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ}
proof_archive 661 "hZFBSsNAGIX3PcVbJhCC7iQQoRvdeYFSQ9v5QweTTM3MJMSVi1LqqlTwBp7CQ3iInMR/ktaItbgZZjLvfe/lH0EpbGGUXSxJwCuRIcKNLHDlwxv3e00G7frNRxSPgHa7R80Xt5a0gSktBZAp6vAyrGYZX79gDLOkAkY98OqQNSjThIuR4DgGSkG/s6rDXqDdvP6An6vBke32GTJwVumfpnvtZu+1252TDE06sR+163f/2InVqqR8GENCj/9NwhP8oS/DXdCHDXN05jHuIfxOxllxN7dzPxkch+KMFVujGPOGyWWNiV6qGn+wO+YOiTxCgxPVvIGW+WrKJFukKhOD4gBno2lWFK5KJRJtc3ifH1Gc2gLJd9f4+ud7OJiDQhVZg0lnlIaSJypVkFOe2EJWgZMmrMok6eBuZsLFTBsXMBzYNBw6dz+E6egL"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Express both translated sibling requirements
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ}
proof_archive 793 "jVLLSsQwFN37FWfZQCnqSgZGcaEu/YBBSm1vbcY01SSdqTsXMszOB7h2I/jAvXs/pV/iTTsOg6hYKO3JPfeck5u4gipDJcrEntq41rLSCAwUBtiXGlsCgYXrkSWH9uqelyaLcoZ2doeDmqyDMzUJDNbAT6IcAk2UwcCinb+iAwqOm1lIZgRvMhEYdg2AzBG080uMmT6HDeFB0wN5jHEIS8TZ8lpDYrgNRUl+mLMMp5FCoBFMflqoYVXM/VtMrYi5gvRSzevNblnzGjKEq0652yzpg/bqUYCUJaxjMMTxBTcqnhbvSX6NSvhKx482okmimGIol5qwdx45k2iLnRjBEgQ8xDhR6vdB+vRjn/7jrdtOjrHoEv8R1Z/nVLq0iKUjNhS+4+Md1CSpQ1rpE7NrTjpzxL0HNbwRtqq91UpzQE2q6ozj5Ki/dKwsz1BpdYGRrlzMb1hS2V+soy6cmWLUzm6QSUOpiy1L2fD7Qk/tQ7UPz96+8PaL/wZF42EBnlgktWIswp8qxlfah5dwcZS90pLVRKRkiaCINvyZ83cTHX/tEw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Express both translated sibling requirements
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ}
proof_archive 637 "lVG7TsMwFN37FWeMpagzqhQQCxILLGwVRE5z01p17GA7fewIdUMM/ASflS/h2n0hVQxsPveccx/HNTXojWoU1cgcNCa4UwZXAplH2CNPAcPbF5dqLqTXpBgB9yaMg32QAZnUAR5NbyBRXCPCkGDFkKVIpcwQj3GsGXbfSECjEknYR9/w/pn1Jth+tkhCzeUX1EKMwoKso/a4a0mv/1o3rXC8M/qiukbBS0j3JCtNONcnBaotO9wa0xOfH9zPTMiu01vMrJm7Wzc/53BJ7YMRTPCNtAmQf2jCL03FT6/aDtawbnoKhI/OO7smR3XOntL3bdzGUaMMgVGZesI1OkW6QhlDvSlZRBs54w9opV/6kk+xJp0r+YNWYhycND5llGlZkfZlZcMCWeyiYg9Nsnls2JKtoIS4ZPSBSU2QPnLYfUDlCHZJ+2EHL88UY79t29EP"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Group the subset prices by cardinality.
-- CodeWLiveCollect.contract_eq by PiHiker via matejbester #974.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
proof_archive 2349 "hVXNbttGEL77Kea4bNaEdAtUKAEPNnLoH2DfXIWgyaWXKLmklytZSlGgh8BwemoKNNcURQ/tE7TnPoqepDOzS5pyINQ/0v7NN9/MfLNbqBK6tq1B1LCA/dtfI1gsYf/wHjr8fACbmRsFzyXUVXONa/WJ06q1qoF+fe1alwXL88rA8wi+v/DjXjkC+wGExoUL2P90P0ChgxPAn7Vx7TrXqoAZ1Hhk6XnU8QYxTycULh6d8x7yu94hhL2DqxFEkle361Tcr5u0s22R0kwy6ApP55rdC8LdDoQlu9mF6VxCVcKWnewf3iEnjNWAa7/DTyIptnIXgap7BbMICaeI21dNB62pd3CFGOx9bapN2hq1CiT39z8DrZdV7ZSlVZ1tFJyjW0FnY78B5dpgkIEaLF9A90gliqsmQ/7kgxaXQzrhW+Q5pARAbR1seTQh1qgm7YuqLCWN2JBHDMkjz4CHxEg6u1ZpZopVAM1yrOfHP4khfnVSd1LtP/5FJBXsP/wDiSliLIBtkXTVf+EAT7AtQDDSM6nnwQan+LeVeoYLuCxtWeMI/4bknFFMlDTmDRpEuVj6BKH9VA/RJMvnkkx8pgSdTsOvVmRGyaMEaRWtIHNwNjE9k19lLs6KIkVhp3lmcsW68bETbN6aGwvINBQqJUhBVFJ1S2yiuN81zUmBLWVVsc5V8U3orGLoLZEc9AcuvHlsO/SW1Q4Sxu8ZfX//XuCRaTv0j+0QvS6ixf7tH1Hw2bQb9bVR5LE67rH0W7C//wXI+CkH7IGKPSVe/yUQgRKPnbLjCh37JsCd8TrolKq94+PB+saf5oZSk5CYR+6EkIB4ekgksbIZ+qyiaJQ75onK+SaUcQShuvVdXTn85hMaO2r5gr2zujRBmNZ9iXoPsJCEW6ls6+KAI9aEt7D+m7TWXJhBNRScdQEDvfh+oV2+hto7ZTH61B8DLUlb6jYlmRl1I4ebAcdpUfXOVtceIes6bFxWXGJvQKTwDP79Owr5KytM1KeSvAR9SeReppNIHdag4jvkkoKmc9wL2FHU7QPFGC8LtFbeRTFeHgfxDGE4mWe2CNO0LVOfStpAPGygPJfNuuaw8B6U9I1z7jDKAP6vDkvDLjiLlJ4JIqWUxN3VGR4UBqVwqFZqDDt5qoR5No8kmDjXbYtFwb0ffwchTufcKa8tfAa+q04t9U80Kri1RWUyu/ufhtUzXJlxRhOa0utXD9PjCvcBJDFljuCPSXi0lKg7yVZP35FRVqySlBHFdrEkOlRfy1fH0YAZ7piGevACZw2xgvBuEx0FSk9TuIIiijlcQhjbfPIAsc0rWvhEXojdTZRpPN673zCbbA/+AVGfh0sXMy386/IqmtjdjXb1Ebv6iR2r+YoIS22kvhsSehi+upVhoXeyJ/2iFEm2NOTn/D8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Two distinguished leaves have unit-free
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
proof_archive 1221 "fVO7jtswEOz9FdscQAKC4PJgwAFcXIAAeRXpgotAmStbAEXqKMp37gMjSZUUqa9JkeSz9CXZpSS/4rvCMLnax8zsUGMBK+/aGjUIAxpm0H3+KUEs6PSytA2GPjCbTwA8Vm6D7yyCgSksQBwHDBWl6FWDMJWUDCBqo0oL4ig+HIxMl8pr0JJG1c5RtZyENTpqOOLJ8I4hRRhwTXlPgxNrCiyg+7YDr+wKOX0WIYzcTLpRTG8Bc1Am0H/RWmhh/gJEt/shWhtcu1xT5pSItPCJoMVxv5g65FvqtlYbhBuKTqH78hUusIpDYjo0ZVWzYvfwccCQdLvv4LwurfLbPaCMOgrrwhussr5LBpmMuTWiORwiHY+6XaJ+T4olRIN/t/QBH9QyQNNW2dLZlQdfmMivgXXDFAkPA2naPLig4qpERQNrd4+eVEyrmjJlGkg9qpG3E02+oH4VQz3xRQPhkjNe2ZAG91YFECxvE8crns3XEK85XU+XQn2FxSi6Ik3/Qrx0j7/N1XVCzdLK6YzqMxBEQeOy1Ci7xz+Qy4NduCYjaqdmac5R9r0NQTuySQ++KE1Azz04nfTf9x4keMaKF/SIHEfxxj1z3pwwKP9B5QahN1qsPreXYAFi2RU8L8Me0BxMTwU4kuID7WEsxLvMFVxu0rJ5HeTgSjZWa8uijC8tGY7JgDu5YV+pujZbiJ5a+NVhyf9/6rfOvWnTPF49kROOcvK9dY+efP8o6EGWzo4rEfsd8+M4u8rJPw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Enumerate the masks for a single and a double
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
proof_archive 1333 "fVRNb9NAEL33V8zRroyVVjmESClCqFCQyoFWXFCxNvY4trpeB+8mTRRxQ1WuReLcC4fyC7jzU/xLmFl/poHmkrFn3ps3byaJMAZUYR5hBE6AMIby2w8XxhMohJohjA5MgnmBWVMV5Newqeu+gpNQhDCBAZTbBxuN2ui5CxvdVgYJx5qy27YjUqcDoM9HIdPoXOhrcCKcGyrVLnGQjPL+IU6lwSLQi6lGAwEEXlLe/9oTphcZOO0ETkzR61QxhF5Aefudvn82DYU04IgVatYQk9hye/dYnAfOs6Mxgz53qvxQFBEcEqanlHRO18Rb3MCnGu4xuUdtrug9rkRI/TIasJIZLxR1m5x0HXRHrF3X1+ssO4hoOfMiDbFyBiknCWZAwLTbFPGnnJjAEMgTBctUnOcZKkPDEYSLnZtUzSx04NYPhh6HLouTGqs24IR5Ni9Qax6/6eYyg9VihJRr1qKrxb/Lp8QmbYdoR9BbZXyTvxc09L6xiX/0lLV2P4wyj1DH/0CZHRThbu+czjLqxLiea4dA/meiWNO7qL/CjtB129PqBg7wC2zqmemYzyh6k+cRPUFiPbDHBiOKd92wunrGJSD9pWg8mwBddpYqIV+hlJxszOxdVIf2+tVe7/D5yMR8LtcQ5mpWvCxm3QqYBeNUIY8e2DwUsYTqBhN7hi+C3ev9D6cTkIF/frtPURpITEuZiCXCBU/T+/s4463oJnu5lz0mhlpOvSxy38vSFUYfhKp2MSCnLuDSa3fNavVcpoxUuCIV9Is4se7bNqe0keo3Qu1oVX5VYwu406k3laiiIbNeNRw0BudsE9Ymq+xf"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Exact joint and oriented prices by hit count
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
proof_archive 2378 "hVXNjiM1EL7PU9RtumetkBkhZshuFiFYWCFYEOI2CpaTdnc76bYz3c78sNrbCg1HEFw4cUCCN+DOo8yTUFV2pzvZidBkEperXD+fvypnOgdtM2MLSFZQg4UJPLz9LYXJ9AjA5LCCKZyCL7WFBEULz9CKxblq9bfKa9zTVat7uU7hBBpcfaotOtlToq4/eZRh/ExbVxurvHEYftodhe/hjPXXqtrojz0kRUgOHn78JSSJKS8fS3rMWT7c/8UryysssFa3ZJ1iSctQQyw9VM6Jjo9Q4RpdR53UV3vIJGWNSw7BwjFKGOynP+EDkm1UWhZIaTvlBLMDWLh6bqzGoEmmFybTkDCqKR5YuNazW15QpnwEINnJlDL5PX1vH7j5HVo3N3C5ViaTqqrQuKTPsdjuWCjpcyxiGiI4FkNfM3RTqmsNLzFSEq9jQiGxkj+wOo4F1jW1tJsaLqMJnZvfyQVebwvlCg8ze3D33384L5PLtSOV6FeuMdr6GdfZH2bY6BKfPX0OranX4Gx1B5cBMbwU6ZsN/YqSfJFAv7nCOxSvlB+hHy/rTdULa3cToiAMsnBoCbnRVSbJ/U6OVhcxx7g66FC0VyIz17Qv6RdBrWdbBnlVSK/xIpMl1vOZsXD+Id6t39I1pJNl36kCUU1aVyMZkvGETM/eT0fIfHgCPiXGsnKJ3P8VPBGYld2lDxAK7gS6IAv5g24cp0wLiUrCoF1Xxvclf72mWx9RhJGxyxdXfFrfemnyfBbsBhEanW0W+hPvGrRkxNnuKeD5Qm2rV21rCqszyf37ePd2LTXE53UVhYs32EEkVIF2KcP1etuKb2IrIkngvGs9G4QIbUwBqHHGiN4Y/ypuoSkk3VwhZYDz/3prCHN0LZTNqHzZmKL0UFaiu3UR/W8BR7MWbowvocQti/jC9DnoW7Xwg2ETOrwcnUKCPcaQpiie7WwMzjN7aUy2m7l3XlWHJqWGHJlTgYI5ZDsT8+H+Zx6X9zh6baHhXPCW3dliQJMvzbUevbDZiFsHLi6QzthPd1+pdtXiPbo5hEg8Z2MwDF8/OT+xyOOTOM+G2Hsy3tKmL4NH76FKHmNOMiwt5FtqFDXe9gUW8zevyLDMeTgRrU7Zdb41yYPJYRZGbjVaZd80ZqG5BkopECzkUPWTe3AvnWVgW8XfbD85zLk4iJPhMwefO5d9gVjvA94dOjSHuZV7lX93zF6iR4EjL0YQpRelnnVHHzfRAvEsV2S1sblDXvTg9NXv9s92irabWuA/jU9y0OicHkfaWThbNNDkFeQbG54y4vs7Gn7SUPORjM/f3uTh/sbORAx1LZnPI8yjpHd2d8emgeY9pZmDL0GCRDbvvgPdzMdobjE7+g8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Apply the symmetry multiplicities before
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
open Live.High.Cache.Paired.Face (orders)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
proof_archive 2652 "xVbNbhs3EL77KebIlRa2pCqu7EYBClStD21qFL0Z8oISudqFuKTK5eqnP0BRFEF7TIBcckkPPaRP0HsfRU/SIfdfkpP6VBjw7izJb76Z+WYoxkMIMyE+4xIIhRkwuIb9r689uB4D41IlsaQmVhI6QAa94eieVm8zfBvdM8/D5+WTJx9dnrEC7XmWAFnkSLB/8SpHJEvgEIKBAz9nAIIbWAMRzm2azYwyVHxqYAFLIGq1UmlsOHCvYYQeIokcCxEG9/2rnqW2hj50YdBZwwCfQ3wOPUeMynTD9WleJRf4ihodby2LMJMtuuNn6KUMzvJqLl5UScz5mIgrzRNAMCqCNP6eH2YXwQA+j6XZrfj5nGoG5Fu7GY9kPEfxYAwPpNwSnO0QI42TFSgpdnDnjvtfbyTX/hcZT43fhA9WWrH2F4zw4EMsp4ipQ1EF4JIdr3nAjgUCPXjajruilclQCVYttoSkqeH4EXcV4LHZ1f40D9ZUYAqO6/TDCf385PJIIoWm0ozrNK8MVjUy+M0gxY+vrFXwpd2ZtRI08bXLYP/7n3BZFgTdH9V2DOShslsKb7zD6ldZiOiaQ8QttUrCCDeC/W/v2p+uqjOY/jlNeQqROu/DJjYRRD9G8PSTZ6A3cBdN3Svj85jxykWILpYYyR+ofZuuukmO3YUH7lAAWkG0dIaDu7Gr6H6Q00GvcRhIvsBNU6AGbpo0b/4jxwl2N7JEvcHIFsAawlHuFTMAGo0f8O8+0Pv7t++MH5n927+KpEcuD5EoHd7m3ur+ulVo2Xx03LDKU5A30J1bc9pH/igCn2HI6Awi49NEZdIEWm0+QKnXJNUraQFqzXHzuWTfqI3vQp1gpQi6z5Pk+ROcVm172LLrQeLfTtt9X4jTLzToP6cGA05NkGSiNihjtbFCGpWhQny1mPOIygU2HhlcW1mXA3UEnbzJ9i9ekkfM5n4xxS5Is/0dNHQd4qDzWMzBw5gl6PDRoMP3gGJz58Hng7hTjOGOu/cuSKElu28MQdWPErV3Imqn9kJ3UukkkDhT7pr7/GI42nKEMRcssIVGw/VWLBfVoBQKL7NA21NAtrArp3I16HZ2Qn+Jo/t8pul8iRcsIVvH4wKXyNb+71dzYK5kijfP3CiN1j9/u0YQOPbjdRCH4f6Xn50c64ntTV1e+JbOUWmKBVZLYEVlj6D0AjydchECkqsh7SIuvA+ynkEWzUKjdi2RAqnc0W9uEQZXo3p1gsFv3Wy3kXb7XmfXmHl5n1tY2yNKcve0pOcqSfLkTIudKuELeirWSVWLhNM0w4sr5P/TtdUu84lLDM8WP3+OFmoNFLOvuH9x3OO1YNwA8/PDNiUuCS31BfhHWr8T7JfAO/sX"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Prove the common terminal integer matrix
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Mean Pair54.Row Finset
open Live.High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
proof_archive 1947 "rVVLj9MwEL73V8yNRFtVtOKxuywgYEGc0ApxAKHFchNnY3DsyHG6lIeE0AotR5C4cOGCBPyt/hJmbCdNd/fAgVZtPJP5PnuedqUwVlSQmcaxuWl1Dm8l7MLq5Nt7SEpaXoY9kCkKFQoSVp9/wrXU62lJQNKe/uqXqJ3C7k2YL0cAJV8IuE+Mpx+A6B5IDdfHMOeNeMydADlZcOVBFsV9oQMUcpHJXMDWK2G1UMhkj+F5zWXOuFLIhGcrq0PUi9c8c7D68RtBtWmkkwvpluNcLpgSzGj8FbhaffwAySPuJhlHV5WYVLWF5D4B5Zj0yrGmzbJgjdyrH39SdHuDNUXlyMWYKYncIWbJUYgZrD59pSfiXoGAAmIsUX7Z+b6Dwn4UZldQsKCiuJ2iPwCJg7YzuIqxfsthDnmflQWunliJUXO2FeBfYkI8lM4ER9Bt/hL2geiJcHEmM60ujMo9AqWmVtLhU4vXDkq4ecvT+ew9jEVQStfccci38OkeqFRU8a35Vh4qpN+GPnErx4/QmCN/1PtNh4qw+yXcfp3W8tJk5r/Tcb8cCFNKyQCN0MxoZ3kuMyeNXvvxlM40KPSHkykkCblACUe30gnCdIMvkDhdA5+dA842oOpCaHS65kvEVnNKjLFSaDfqXWeyaGDvxi3MuF1CI6sajFZLeP5GWMOqVo3xx0g4TMku+llIi532Lobo6WTWr58N1p4jdAC8i8iuWxLiVbEzfI8oURB8SnSdM8g2Wkf1HGvfCLzCsLj/0QqDQu8qOpCfqelgR4W23RcazYdgTFPBioIijicNviRtJbhmldEGilZDTS7dZmn3AmsGY3pgJO6VbO+uTr6n6USJf2BaXMiUnO/QTdoQzjVr01YUV3x4VgWMeAczZjMCNaZK4T9VIv3PsAbD8GhKcwzJ6vQLsH6ujCGZhs1j0Oah3NI+h5mwThZShPF6YRK7tMC9ztafKcHjHwtL67RPBobRGn/c0uD0KV1MWYmDtbsVDsgaQ9a0VrBC0NxC49J1RjHwOAIOxrdZaHMPvItnqO16znXke5DMvJcvpjvDAeRvDivwSigYznLc4nC07gWc+7EN8H/dGvRAjTZai6PQHslGobPz3zS22ZlLI9wi2tiK6bZKu+RjCeWMbqOzRzjAnN4d/QU="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Replay a common terminal matrix with the
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Matrix Starts Holds fare)
open Radix Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q k : ℕ} {A : Matrix} {g : Laws}
abbrev Store := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def Verified (k : ℕ) (A : Matrix) (u : Store) :=
  ∀ e f, orders k e f → ∀ a b d, 0 < a+b → a+b+d ≤ 6 →
    RowOk 79 (u e f a b d) ∧ ∀ t < 79, get (u e f a b d) t = A e f t a b d
def startAt (q : ℕ) (u : Store) (e f x : ℕ) :=
  Flow.cells q 7 fun n d _ =>
    if x ≤ n ∧ 0 < n ∧ n+d ≤ 6 then u e f x (n-x) d else 0
variable {u : Store} {e f : ℕ}
proof_archive 2655 "pVbdauNGFL7PU5xLi2hF7V22cbpOSRZ2UwhtSSC9CEZMpJFnbFlyNKPYDntZSntb6PXeFNo+Qe/7KH6SfmdGlpXdOBRqY2k8c/7Pdz7JKllWck7GisrG5Yx613RM17LSmZYpzeiU6oB659gsq1RWBluSMmytsLX58beAjg8In/eVTr+b0ZdD6jlbp5buqGZZWkFmRLdryInFIl/TBLJxIvPcYEsXtiqpoJRi/DOLXFvcC7mypGh0QnIlEsthsalzWlGveAGLKfVu11TO5UQEnWUQ9bfarW5VLuMHCSfxgX2Urirz1PznjH2e507nFMlxPJ/musvUp7UiZGFpQWqBvWpJN41CWEmRxohO30schpmo5Bgit+s4EUYa5H4M7c0vv0P5C9r8/Aeub9o13w9x7TuJ11D8529SArY44WNqDC84nM3HP1U0iPrhtkibj3+5VDgcncWL0rB82CxVuxg7qbb+Mb6u/nDOHcC9H+zrwgDCyvq4jJ4vqCzQeHZXyAl8TKR1PQm1lbGReTY+SGVGIr0XRSIvyyX6cofKNxjrTbC6EEuDZY3llUUbA39Km59+JdaAtw+oC/p+M3brPq8XIpmhr2xs8qhfgZMpDgdPSOlUYo1VNyB/WAOAh/0gCFowZboyNuaGljUqpe4Q151rzOAo2AOve5HrFAeXdS4ZYZMtvq5UpYvEvC/z7K0oUp0KK6O3ZSp/iL4XupJpdKELGV3w9qUUVXTFGXlEzp6Ot79DZS4tGf7XqUMDzI4mV6+SGfwweEyY1YXrviq5VN3ZucZe+HXsEeUhPyU17QLeV/YTvD+GuuggFge8SwwTdsbYuVEiTJSoJjJ0tX4nZYih/lZYtuNgr5AVT8UhQInfAL+XNEJ6LnNnRjQYzEuRhu90EZl6HteFvo+zsq7GVBtdTHZxb6dAhEaVS7p7wbCHdfyAGGL7W7yPm8o+sDcuFlMDgp/r1ZkuGLyZyJGTYwyYaWeH1+42cNeXuBpHI9u0zFzkOfU8s9CV//fQMk0PHpi0Y//15OcUz5xSOz5qD5sRYRBbi1PktS0wEmQD021EcOc02CP3sjv4aDh62GufIUBFC3E2ohgPwkeHPhYT6d3qDNGMMKaYpILmUhQDjuXIVeiBhnyXKJx3jONX/vgo8PdhI3bU3IeBz8FjBbanAPviEdSYUZxPT03dRs88Ru2y5IR6vvRc1e46POPwXPIemr6qoZqNg7Ap6RlH/rSIp9QOITawhnOEYavaPQSaqBxTNlExRJ8Ja2+4Bz4g1GxPzHw2fC4fzma/8nCfMufxeZ5tVuMOexbaqJjfCf4vd16KVK/AiotcrB1D8kvJM8y448Ud2z0mc8RzTc4fWK4lOgBnx3XOs5u5HDTBQwluMdJGczmPv0mSCDVQUw9+z20Gekttldv4QO7VBGzhhqnZM3WS4J1odNJA6gmC5o9/nfIM66cSAcc+4EbEOyzozVcnn1lxm/753tjYccluPhz9vR69woMSja6yPOzYCL1i91UBRYxDiHGt/gU="
end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Pack all 79 coefficients of an admissible
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (Matrix Certified)
open Radix Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {q k : ℕ} {A : Matrix} {g : Laws}
proof_archive 1386 "jVRNjxJBEL3vr6ibMwshwEGzuLhhSQgXNdHEi8HOMNPDdBh6SNPIsmriwZg9m3jeo/oLvPtT+CW+6p6BgayJhEx/1KtX1a+qO5EpTdc6ySX1aPflO+2+fqOgmmAMq8kZ0UdqN0lQ/xm13Uo3Ok1KeZ1Smxp0TecVmaYgXWuy3hjYRicMz2wmCyMXJSahQPugIcC18H4nc1t3n8FxSZrj8KT7rnPxOKQe4hO9KjYv5xxqHzRFunc/6m4zaY/tSMlx9fo03YJG6WQdW1VomGdSSxPl6lbpGUAbZTN30FtpCpzEBTUbeuv5Jm4tb6LY0u7+pyk2wgFF0x8948MHLyLb0oUVufVW7IctmavF7v6XI1+t4xixVVZFyJGyjVTOKZ6K6ABZ9F7SmM1wcsgyoENmJdSHZnaO7aJktkYgmSDjyjkgJ7cH6hpuhDow6hL1hYdsWRPpFUTdUiJjlcgadsgISC7iApBRTXlOM3xQQCNTpSUriP+VaF4JKOO/zv7nN2pkWTm3JIqjlVzhuGV5+LcvkWMftjqTp2Vh/pXuXnl78OruvcatTqtDooofLZf5liBOkYryK8HY61+fH5/QtbmnhxuzLta5iJKkyWOhZRNziLNYTEpY1UC8D2oejJqhkqMy/J5pif7ijB+dunL1mD6Xwg+pxS3lI3RPBEQD/I+GnhYqPqCUtwUQi2xYaTvmlW8jL89p14VnCT80kZ5TMEA/PY+sUTe4x/Ta4kmoOl2i0SKaUuKvQintk4vDNRg4jPWow4MCYjErioQ+mOOH5BMeEuwMpbEqVXhzDM1pUD0gb6Txu9hDPTk9tvVhrNLJijKjbEnZglOoXi+kJY4uHiKVHm6n5haiEn8B"
variable {u : Store}
theorem begin_row {v : Rows}
    (h : Flow.same (waveF q k g (startAt q u)) v = true) :
    advanceRows q k g u 1 = v := by
  rw [wave_f] at h
  rw [advanceRows]
  exact beq_iff_eq.mp h
theorem advance_row {w v : Rows} {n : ℕ}
    (h : advanceRows q k g u (n+1) = v)
    (hu : Flow.same (waveF q k g (waveR q g v)) w = true) :
    advanceRows q k g u (n+2) = w := by
  rw [wave_r,wave_f] at hu
  rw [advanceRows,h]
  exact beq_iff_eq.mp hu
end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. The 64 alternative leaves together contribute
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q : ℕ} [NeZero U] {e : Bool}
proof_archive 899 "dZLPbtNAEMbveYo52pJlkQiBMLg90RPigBTRqopWG3scb7vejXfXWUA9Vqjc6IELl16QgNfykzDrOGlTlRy84/nzefaXz9WoDTaw1kI5ttSdKi1EHjL4qI0sYQ5tDNkE6PcM+m+/YMNlh5SOhKo0+Bj6m99PJKlzClkOy880W9RcrXAUsAV9kIp+mHzwFkao2WAlFEJ/9+eYJVohW3NXg+/v/oaih/NhJOm/fg+6ZoUM22StPaPeBbV0tAIt3nBr6Q0/8cJB1yBXTGmlcAVVp4BBfkS7gV1L4eDN6yNQ2jRMdc3E7YhwUTIpGuGYH1BEhqi8VeWHTiK0gDFEl5Tpr39QdEHRiVDw8lX8H3wmDYrvtafkJVwcsnrxfA8rXHH8ym5iuKytaTTqb26BcdJ/h3yDNoFomvXXP+MY8iAyKIyYuoYVWlmXFNyUrFNikyjbdJJ4MToSCPEIDfb3h/Ot8mJx/18EKYmMjgEe3+I7ZtRRUy+chuUPHOR3pTNa9ZFxuHRoSGQH4JGFniiPZhr2PDTqPMvnBLzN8jZwT6eJT2f03DruhBdISiE1i++tUehmGa6ljUDlKD+4gIkqGIZLyVaaSwuVMNbB1Wih03S2j88exF/Q6ACHQMLVsOE2HwW6IV+NVTqqMDoNUnHqDFc2KE3+AQ=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Replay the masked opening reader with a
namespace Pair54.Row.Live.Radix.Replay
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
open Paired.Line (World)
open Paired.Line.Late (EndRule)
open PairedRows (gather second_ok clear_masks)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q k : ℕ} [NeZero U] {e : Bool} (r : ∀ q, EndRule q e) {w : ℕ → Rows}
theorem cell_short (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hr : (r q).Invariant) (hk : k = 1 ∨ k = 2) (heads : Heads U k)
    (hw : finished r q k w) (j : Fin 79) :
    digits w U q k j.val ≤ 2^196 := by
  have B := (measured_column r hu lq hq hr hk heads hw j).1
  have C : (↑(digits w U q k j.val) : ℚ) ≤ 2^190 * 64 := by
    refine le_trans B (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_trans (umean_mono fun x => Paired.Line.Late.paid_limit_world (r q) k j x)
      (umean_const (Paired.Line.World U q) (64:ℚ)).le
  have D := C.trans (show (2:ℚ)^190 * 64 ≤ 2^196 by norm_num)
  exact_mod_cast D
theorem read_row (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (hr : (r q).Invariant) (hk : k = 1 ∨ k = 2) (heads : Heads U k)
    (hw : finished r q k w) (grid : GridOk 79 (w 6)) (j : Fin 79) :
    digits w U q k j.val = get (PairedRows.gather q U k (w 6)) j.val := by
  have H : digits w U q k j.val =
      finalAt q 7 (weights U 0) (weights U 1) (weights U 2) (weights U 3)
        (w 6) (book k).first (second U k false) (second U k true) j.val :=
    clear_masks (n := min q 11) (fun i => normBin w U q k j.val (i+1))
      (cell_short r hu lq hq hr hk heads hw j)
  have x : weights U 0 + weights U 1 ≤ 4 := by
    rcases hu with rfl|rfl|rfl <;> decide
  have y : weights U 2 + weights U 3 ≤ 64 := by
    rcases hu with rfl|rfl|rfl <;> decide
  rw [H,PairedRows.gather,← read]
  exact (final_read grid j.isLt (second_ok U k false)
    (second_ok U k true) (checked k).first x y hq).symm
end
end Pair54.Row.Live.Radix.Replay
-- 2026-12-18, Kasimir. Reduce each last-leaf payment to two readings
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Radix Flow
open ShrincsGolfCandidate.CodeW
open Paired.Line.Late (scope prob net units finalRule finalInvariant)
open Paired.Line.Late.Rear (answer certified_all)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q n d k : ℕ} [NeZero U] {g : Laws}
proof_archive 1772 "rVTPaxNBFL7nr3i37tYQzVKiDUaRHqpQsARKG0TDZHeyu9nJzGZ2tkkr3qTUmwhePAv6d+Uv8b2Z3SSkCShIDtmZ9/N73/cm4mPQpTxjhoM3gwy6sPz83Qcvxq8zNi/wU7tLWN59c8ZurwHAomsmQ95X8wIoMAZvxGQGHpPFnGvQkPl+I6L8PORpbsCTEMEVDOoa3R6UMjUF0L3XOYJDOBFp3uJa+1jAG5cSJtB7AdYUc4PBk9Y1E/4u26CyNUzCleZTLMuioZJ8BwAvKS08yVt9VSL0C7wTM7wLYPnlJ8zIhY4zewyeUT/YUULzyaAHbVje/7ZfAblipQItr+3/BQIHD1tJI7zrl4IXNB6X4uOV6+UTRuHXOUs1j2iGrZhh4xorYjy2XHHiJquh42OtK5yZzdLnuWA3rVCJcioxYLYjhAL2TpBmP7rBXAm75nBCx5Brk45THg2ZEMRebb0k66riNBfc8AhjvHEq0yIZxhqB4rQs/cNYKTT6YPH7dY5TxHqKfm8zeHq8E13dEICew7vKoVkkag6d3tGjAK2gx6K5Ibv31p0vWGggZ2GGrasMhu6HNkTPFwYmDZdzefcVEopxEaGSsX6lY6elhZvS4QKpq7Ba/Wisbx1SckDETBCjeNSOUFQSCofgW+Mbec10yqRBbEgBCsaJ4xJHMFlrU7DCDAuhzH8UJ0l9rcE2epm52rgJHqiyjcNf3v+qTsFKo8a29IM0Sp9PbB1DZSN7fA4RHXI8GGvzZBf9/cfRSuQDuP0Lobc3pdDeFHq1bwd7Q4PN0GAdOqinQat6a7ur35/q+amXyLt1TQcf2scd63iO6e0LNFVTjhR6RahybvdrzETBfci1GiFaXCSzlqzmSD2vV8TKYDhSpYzW4iBuiA1ve8uIpu27oIKwf792pKk2rtX+9+BgFYwSQcaRZeT2Ja1QmDAZ82qOFUCBM7+w7zYNxr7dWyT6D7jxqx3cTtFcPdJ6Y5NaqRS07L6dW4ULkqZ7HvZEaBdBU67AQHKwXneVNf4A"
end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Pack the two fixed 10 by 10 by 8 arrays
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 5315 "7VjLbhvJFd37K2oTgJQFod59y4kMJJPFLIJsMot5wBaqqqstwnyZpMaS11nkB/IN+a/5kpxbTTabkmghRlZBeiN2Vd1b5577bLWlE13c7n6IaV7EZCHeiD+tVvMp/v7293+KN9di1omF2N2W5Ssh5D1JE1WUydqgom2slE02pIKM2TpF1vOKT841MSrTBUeOpPTFKOUoSNMoTTZjxegUdG6iLrIjCEnntKXOeq2dzGSwZE1IOZGNKstAGnp0UZDJRisjPWFZqgZbVgJSlMAhn3ueQUjGK5LRWqW8dbyik3E+hmBSMGQZc9SdskRkjJJkcJfrdAgqN1pH2ZJhzEprKtZFrWQkDT0wOeRIVkN9Q4oxRyWzz5DpJPQyZsMApNLSSz7xLGZvnGoIRnXKWeaw0QDiKZBJytiKMCdmjVrjQo/QW51Ze9btAWHQPkjrPcD1CG1SHeVsi0p7hCYEn+EbD0Q9Qpxrs7OqyLBHCGY9L2dp5LnHt0YGZ6mwJlu9HHQJwApvK7iz+j2mVpcm6Ux7hEk3AQzFAaGTWssicf8BIehM2DR5QIibtAWr9oiwwMP1xICwxWFsenn+AdIITY0HY52tcdhqCsr6ooNsbUXYRJe7AiMM7Tns4F8wpI8ILaIxyTFCrxw2Rwh1AxkgOiLkIGEbRggjb2b5tcdpbWQhV9gftmZKAb8tOa+hwFaEFIqF6qQi7RHukyQeETrEd2PHCPsgHSMsFOwJQhbPpwibs2E8PP3t2XowBoUcdRlCIZuCFG5sjUPP0eMR5or2cViU4qDWR4SevWpPEGLzFKGjxwizVPkxoBcfZLvMTS06AMEKtKOSPYMoAFERsm5UqCSJ9nEYwZixSh4ROkKkyjFCSb348UlPOLQk//OnZj9u9yClgpDwqOMYQ0JJ1VudQS/cAdroGHV8eEQKMacnCPxBfHjMtyD833jQDMt8W/qOGNoQk7SNCuSp1m7bNhqx3SLBuLv4pDtnfa2DKISeewl6jSLfIeWKNRErJhpCVreoMn2VtS5kStlm1SJREHScsY4rdYR/kTORIxJly3NCdZyWhSOAiL1pOS3PFJImGO+awiUXmhz0+M4o53yt3T1CKEWljqhgiXsJ7HIUvewySqZBKmvothmi6CWdymiUSFNpCpIG0VSg19es5vTBoIDjHXK+9r8iU64RSPuQUvU6Tu3zIdVIo1oX6wyB/gdL0dRya3TtdnsO0Usc1jFEHBB2EZWagJBv07KfKlDG4RtDLqvKakAd5OP1/prn3P+4ZHmpDpWaMpxSqo5jFr3QXQ4I0e1RqiGKVGxaGT3B2pQx/NQZwral9hKyevC75D4Pzpkh7tDwKjpSnYzY74k6hFa9Xx3qYORmkAeEPCRx2RplbaCXu0uMDUdA0gHhWP0uo2Y+GgwOoe9/PUJMT6jXsnKIkMzEk9GAsMBkp0cIMSulvrsNCBsMMTgxQlg4SE7rDr3cXVo0pTZiDjNMc2Evq2QTRgQMfn2mYAZ0GRm4v4K9jFRigsMRocFka/QYIaf0CUIu7I8qY/iWyoj+FygWy2MssptzR/O8ieLRt9jCEwNX7wjXNodMKYQphxCpIw4bjtQRgo4eIyT5eDQ231L1dML43pRaXeA4XDmaO/bVBlYFHrjV0F2QaLX/ubGXLUuMEdITDv87lZq/OyzqURj6HbrvYR4f5XIGh83Yp48z5emwbuT/n2NHbPlTcrZs/7gbf0dO7sWD+NJ/TuKr8hqNc3L84FyIt2/fikm4mEzuL5R8/TC9oNdfptOp+J1AYaw6d3zyh7I9UYsP022OS6Gk6O6W4l5cvz1ZeBgWqL5/wTuu/mvcXaXyCRB6oAtR4QHmpsSKfF5+LXOxmO43XuHLd7UpC9FtVstdRfFmhGi3uSviuv8DSOlBtCXP2iJefyybZZkP4lC/eSLdRR4hvibO9n+6m+WPL1CKj/R78Qc2/rd//Au7w88v+En1812cmtyPL89bPaCuV98wX2dv38M7aL0+o7I3D0g3n8UvVeQdXrbr+WyHv8tyvxO3vYuEuI2/FvH9CVOLU5Zy3JatWPxelPuYdwO5h/fBV1Xd3bJbzduRsrgT3x8v+vEQS8vS4tbbK3Xc+2m89yP29Hj35/HuT3VX190eBcda+XSz6m4QcSDxphrw88FcxOem6z28fs7Bb8R3d6ngZS3aE1/vCa83TRazpZjk+Wz959mH2U7cXymxFnI6XnvAGpS8f/9etFPsTc9I6iqrHsnqE2n1FWkNaf1EWo+kNaTZ3k182J6399TayeQvs+3uahOXH4qg6dUirmtCr5nA9TH0mKULMZ8tEv+cXm3vFsfkw33PRfEzV/bYepUtgq6dbUreDQuHKN7OFmuxWs4fxC8scNkfu2Q8l/lud3lInHfV3s+3K/7nWhEdVGwFIlCkEyM/l9mH211p/3a3AH+rxRrxA5wfRRHb6VDgKvNnj6JQTo+lr5rR15ce+XtcetEv1zg8rKaBpYqy0vQ80P76asrpgWux3sxy6eFsynaLdBhOTHsdT3mrmi73rrmsGi6PCoafN6uP/DvNluW71XZ38g7nbd+9+jc="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Project the masked ranks into numerals
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Pair54.Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
proof_archive 1025 "lVNBbtswELz7FXMUU0FofEzrAEmuRQ/JMTAMSqQiopKokpRlATkWORcFij6oP/FLuqTMWDZSoL1Rw+Hu7OxIyBK1dE4aJB2ucNfnEr9/Yf/tJ0NSRmT/8mOCrlYLoNSmkOiyy+wSZd+CY3U9A5cHOD+HlwEuCKYiwGfusqav6XLpWyU8zdOCsYWrpDayOejayK//KC0UPQzTocQqVL6gE7Un5chHoljVdNBtPeJx4qb3XKhdFoRSszU+friGKeuFIG9Kbt2NEEh2lhp+UtYhmQv5u0memxlZIGm0U1vpBfjxN96VQHtPbwnoCNp60PvBfa/jDAxbhp19tcTL2fD/1hOciaPQS+/NINVT5aR46JsJigapVvSFU7r18KBcRdgzWlV7jd4X/1no1pJAYqgq7rOoePsk5xt4d950E4hmiN6T36mq1gENi3mcyVpPG+itpHklvRewcJS2nCacpTGuqNBNxwt3q/UXSFgW7N5FdW/SSriJNkbaMZaJP3R6QGL4SPJ5bSWVGyEYODu/dqZ/vc2PGQ7qQ4TfHmCSFkY8JVB4jaI/J8g10p4w2FTjsDBv5/7lO4ZK1yHBpykP1dOYnDSwjiH/Aw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Only the two children nearest each target
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
def retain (c v : ℕ) := if v = c then c else 0
theorem clip_rule (x p j : ℕ) :
    clipDigit x p j =
      if agr 3 j 0 p then if agr 3 (j+1) 0 p then x else retain (cap3 j) x
      else cap3 j := by
  unfold clipDigit retain
  split_ifs <;> omega
section
variable (lookup : Bool → ℕ → ℕ → ℕ → ℕ)
proof_archive 3601 "rZXNjtowFIX3fYq7TIiE8CUkMC2zaLus1E13VRnlx9CI/KAQNMy+i75An6HvNU/S62BIQmIPRmUR4mPfc/0dkxDzNeySaMtjsDJ4gI9FkdpgHeGFBp8OIafBDmIavP76Y8PD8h1AWhTbww4yugWqSnKwojTZfU42SQXHMYMdTOy29kIauaxWK4htmrMVlVjXsqta7FQzTTVSNfaqsVWNVB0TcsiDbK8m7vJa1pdkX43LIN9wmNvjLNjB+pBTs+XjObxzJiB8RGAjSJMsFLf2eH/I6q4pD+Ik3yj7dtKVhCWvAvpeiGDt1pAytW369mvnoPqa8zd8eQUB3YKwFadEDlIOGxnrCbxMVeep9kbweitCaG89IEvrbIiXpf7pPGjfI7BwNZ/b4AyWNQW1gS3rTmUe8051KEJuaita7oArRJlz+1BkTN+ei/8V01AAtCpSJnbJVRGTb56L31sZnVb6w5ENLeyfjibF6icvSp7BnmZS/kS/bLDE9qLWO6J+PgMndHAUOe4ohiWNrNCxohGTl7h/oddC/RHxhS9QZHwTXNrFxSG8bsf7DSMnpoZcNqy7yQ68f9E2FA/vnknr+kmeACNfcTrw+vtvozOpU8bdCawnWFecDonukDgbEr0h0ZfiiSPmURJzcLa8zHnaBcIuECqAsN8D5eIe5XRotTskzoZEb0j0pagFEi/5yUQ8weefAbT+DYhuQh5H6VE+w3cx+1QeUv4DPrx/hHJ95cU0XszQCzVeaObF1IzMlJExjZchI0ONl2Bs3lW3m6IaFk1hkWm8WLPBhZEpakwFtX+711QNOzWFnTKN172wU9SYGsK6ali3hr1ngy7TmArqhYEXarwMYWdq2NndsDOmMTWEnaHGyxDWU8N6d8N6TGNqCOuhxssQ1lfD+nfD+kxjagjro8brBth/"
end
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Only the two children nearest each target
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
proof_archive 2098 "7VTLbtpAFN3nK+7SkCvEjF8Iia6zgC+IiGXsi2PJL9mmNKyrqutK/Yb+F1/SO+NHbEI2SbqIVJDMOXdeZy7Hp36kvKQU6KufeHlG3r4kAmMNG1jC+fvvCRinBsH5xy9duQH+GHdcPcEcVrCG888/jAXjTYslY9Fic4CtAbYH2BlgV+H2FB92EEDYa4muaqE5lyMtxudJJDRVenaKSk2VpEBRU1NT03a9pUtKXKhm2JraHXU0dTrqauo2dKl38GHKPZvALctltFFITgN+WtMQVnoOn2Os46qelX4WESwms9QvYH/IoIDVF96x4KUnKCaz6pDCkrU/8bryCPdVnEUJeVzecqWK0wLyLHnigcf8CMM9WdP9HAVKNNFCGx10t7wPlPsEtQg9mc/1gjyrsGdZnDSEzxgMKaaGaI4kkCSSiWQh2UgOkttseTcTyA/Z/QzACF6QF/RKQW5v6gt/fi5LyIfFoneFfHCE82ZnJHG6YyDG9qBvflBfvLwef41+db9Oo0pA178IuEfcF+4F35/vy3fke5E77nl9zN+ZCWKQCZsPzAT6RxYIX1qAxhagsQVobAG6lgq3LLlLhlD/+/TuXAjzw+5/LjQe/Wy2eE6G1hl9OrzBHe07Ll/Nhv4lvpoNss0GCc89fD0d/gI="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Only the two children nearest each target
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
section
variable (lookup : Bool → ℕ → ℕ → ℕ → ℕ)
proof_archive 1462 "5ZPLboJAFED3fsVdQuKCucMjmthF+wHddNdUgjIqcWAmArXs+wv9wX5JRy9RxzHYdNsQMuHMGZ6HZiPUTpSgKpHusg68EqbwqJT0wfuAzhw8tQvhmzFrnisBUqltq6GEw+QMFiIraxsymBrejQDaaqVk3i/sTZHlRbU2k5nWsgPxnsnUXBvSfvNWbQUaZg+gi+VW5Pa5NTD/sFbKdK0yWUNdlNrcuznTK/ljMw1Qb9QevGD6/fnlw3w+Nzc1M/uig1wsi1yMe4PZRuAaaBvcNbhtoGuEthG5RmQboWvEtpG4RmIb8YVxfCdLWeggGB8HRgMeB0aQEWQEkSASRIKcICfICYYEQ4IhwYhgRDAiGBOMCcYEE4IJwQQvPmBZVKfHSq4e+ixMSJgYYXIW3kZNX3azV3fLftmrX5SNbtmHhQNlm2ufyr7fNv6tbbxdHbMNPtg23q6f2wYbbBuvqnPbxtvlxrYRDraNV3/Qv2z7Bw=="
end
proof_archive 619 "fVG7TsQwEOzzFVMmKA2UB6HgakQBHYKTE2+IdXGcsx2FSJQU/AD/wHfdl7BxHjyEKCKvJ7Oz41lJJVwlbItYYoPj63uCTQZVQiLDKXxFDYS/aQiHThV7UO2IgbveTEDEDGNJIyeh3Y4OiDULXRlTJ4ifMfBl2+WUfB8wkWdFjZE1jpPKUuFXYJNFgBVDUJ3BSLLholZtSxIxYfTp4CGQf9nntp7UU+VJ3nYacWF0KwrPntg/XIKya1guu2TiP9QSfqIOTJ1TkijFmMBo5pGnnqy4t90C52sos9MQy59m44qrKerj20eozvgJwdjyzJ+NGVqrCroWbv/rD+8tH8bICuHIoUKvfAVb1i/84eJ8eq5TusX9rJ0G9+mqmJqGdhx56nsTzmWrEyUd47HkHHcu5c7s0yDMho3OVUNb43yAlzuv3z1Enw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. The alternate highest-bit case has one
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live.High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
proof_archive 2132 "rZRLbtswEIb3PsUs5ZgwJOoVG3AXLVBkkZygiA09KEeIXpDsNva6KLou0DP0XjlJhzOS9bC7qwVYnF/fcH5xRB5eVFmrHLI0DxsH1jPAnw7ABAc2ILf39/D+8w9rFmlWL8ipYPdCP5XTTuVZXk+601RvKvitsN5AeIJYRWmsYPGq6kJls0NrXH0Nsl1SHutdUisFxiM8wRrev/+eg3HmEbz/+EUKOTIeUD3j623gkWqdsURX94xv1I/twVhbeWrH7kD3BmNfj9sqAYQQQQwKkouf/U0/ykR5T4YChJRFofYU6lBSqG1FOrQptCls8x2StMFYEy6F2qPSoUehtpno0KfQ55DbHcAdLsUCDS9A3kX4b8QoPeFAkYTkhkisZjymzWFZB8Vewf18mQcVJMcCKth8wHkrzDtDNV82x5z7hnlNmldQFtkJvjQv5TcYzoA+vpjCElLYwhGu8IT/rLtdJ5mgkgRjlV1UFo24REWacYCFBo90pB8pUyhLKCmULZQjlCuUJ5TPUz4sLYF/srsNBqPhJLgKbwjyGSvUabGfxSqB4PAZP0wwsrJ8PVa48B/LMuu6/687NilvURy+wQmDT8cQe7nWTcjUARuGS5unBbwtLTBqdQhwvILTkj4+TYQd0T9Fdq6Rloj6OfA9YNXKcSfr6STT7D7HshF6a1Mk+HNstqEPiDksbnJdcZ8z5jpFkxITB7QxNSq11RXiRBsXNER7BPtkTrYG8FiZOBiAvQdOueEgZHY1WkrtQRu+HDR0xtTB6f+1kzcffyMXM5rAfaOCvBmLzmU/HYukzOIuk1BUg6rCHTY5Dnd4GZf9SadqBc68O+53g6vHqjR6VfG4us7SRbJsty+DrBluauZ5b9EGN8w1vfl2u6VjyenPb9ES1phwrwk5Jrxrwh4T/jXhjAnzmnDHhHVNeGNCXhP+mLAHBK1JlKWVaQq6WXyTdLNYtFi0WJQsShYlizaLNos2iw6LDosOiy6LLosuix6LHoseiz6LPou+HDSQNmT7Wv5kaXtgxcAKgVUPPM/+Ag=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Check all mixed powers of one pair of
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
proof_archive 1292 "fVPNjtMwEL73KeZG0mYjdQ+ttFD2hLRIwKEcV63lJG7jKLGzsUMTxBGhhRMcEPcV78AdjrxFn4SxnU3CsmylNM78fPPNzOeE7UBxzRScrcCrqNgzWPrw69vvm+FzkmBUzPL8uUhYA14GZ3B8/xWjzMs3qVl4CjNYTrNwbqOLOtf83shXVIdxKqVisMC0OUzHJm9xgjbf4FmcUh5YpcBbQwOtA7Mo3nq7nLZY0ltPm9nc97eLiU6ZrFjR5RB2dTdtAvjrEJ1nBcfrL5Dh/7UbQ2BjANZbb2g485Gk51rKzLHZmn6n0G4NWUsoajGzOsClww9okhA8Bg5V1QUpK5nUsd6YOLbjgoGxxlLsK6h2OexqARGkEayewjnBqJS+Yfj9CPlH8ASWpkzBCmLXEhYl+rqat8WQIkFQWw7Po1LPrkKNeQqRwTNuVUeK6W7HpJBCoj2VB1icRLM5HD9+x4JRC7Jge4otnhMf0X7++D93CqSnDjhNJChF3sKlHVzQjzOw66ZKE54EUjDLHB+CXdg3xttO8LyxWBUXe1ecC11JWyml1mVndIETQto4I+pWYYfSj2oDVGPgY9fLwK4jNqgPJUPeskoSuSO5houNE74UMcO6VDMjqE5MXoNXBl7yxmwfMQ+M71PNktd1AejyzEQaM49Bb6j1Jjz1e52OgDux3oNt6Y4prA38v7p9WLFlxWNmEo1u7QW7lSwXRpRcCuM9cJ2i7R0Inhvubkyj6oEFCkbNbmw8higoDQRPMfGuAh5ECF5wpcOClkZPyn116lJ2dQh5/HTjlIB75WnQ3/Be8ccPn60kzU1IEKHikdMOLUtk8Jdard0piQMZFPYH"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Extract any power up to six from one packed
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
proof_archive 973 "jVOxbtswEN39FW+UEsdtMrRAEmcw0KGDi+5BSlDyyaJAiapEWwoMbx3S7kX3Iv/Qvf0Tf0mPFGErQ4EKECge37279060OZmGSqhqRb0wFWGnUOAahy/f8eeHW/aIcsURhcPTE1plqY055EDFKDQBPxFxNCWt3zs+TpmPdkXsWeaOf47kkTNaVdYwlX7EvWeZllSKujGrTWr9dyOrNT1AWnAPecEpTYf7I+f0+OUxxOeyrpnuI3PMqLe4vbmDKWktJzZIpa3UG2lJSK2x61tuaqn6PXYdJJJB+n5Qkzs1pkqpsg1n4BIMv8XVp845UPKpPE9w+PqMN6zN57yrVrNMkV6hQzTOjXxW77yT52/PkhivUG60VYiSqYzZlrpRKbkKvo3gkJd7ohH0eXADh28/XxrIwxO16aZuZeIBxpBcbgkL7nWoc5zYUOJ/R3AzmBjolkz3mp0YC7ieewM+SDvjMLfSInKbNDempWHf5qZDcMwV96Rx/A+gHIAXyQgaLDnaLNpNGfR0o38tyjYV/2fzu9BigbOTv8Xsit/LmF0Ms3gItEzGDotWVWtNwmSCDQjyFg7z+5eHqWzU5ahoGKTndD03mfbUAPUytUdvVmorUslD1UJTZiGwHMgVT9lws3y7KholcsGK1nCiyIniexqdriyjF6B48hc="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Bound the total of all mixed coefficients
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1584 "fVTNbtNAEL73KeZot1bkhEKjQEGABBJSCicuVbJy7Elsde01u2unoeqNAxw5cOfAO3DnUfokzKzt2P2BRtWu529nv++btSkqjTlYdYGFSLNNClcSZvAmK2B6DV5Kewk3335C6INX09fbCo0Fqyv0YXYA9OdyIaS4miJ/gTdZTqf+8gRmp7DaUUhUlnIHZ5EdlWorJApeNJ1lwVvtIME4S9CnQL2FcxkVuKD9aifiyKCBNKRT69EYTiEk+5/fYLK8hPM0DM5wZHZ5DumicXB+thYFbihr4Zrry8h9Gek8fXyp2L24Y3VV5OJp29+BbaEqdRZjA5WXU81XSkm/QeqdWvl38JMDAN0BngHbBBi0cPPlB+VWULc5k8dPOljVtkD9gQ8DuqHDl1OrFuVJeDw9vAc1994n8pU0rrMCgVC3OioMIc7BN1+/g9jSoe852NEZNMTNuKXlCXVlqpzJogXWVQFbEHD6HF4In/5bIkqZ2Q42vIxiOxQS3V3cdrIEPqNWVBZETxkfFKvC2CCOdCKqIqsDk1dS4CdBS0NMU4H6UWuyg0cJG/1Sb8Dj5i65tUs4vH0Hl8iQp2rL8NpdiSM+A7z+3j4pgsEkAFtlOV/ghL7w/T3xWqn8oREZUgxXrQ6u4aohmlq5bohPDX1+jGSWzCNzAV6CpSWb8SEdjVlB9kG/Zf+kUwVdO8aCqLQIY0YhLzUagwkX4UCQozpyUvHhGUyWj6bH4V4e7n6qoGk8HxQK+ir7rVAXvF+Rdl4rY7vvkkgg+IO2l8ZfrdAESabR+UgmAqjv1DJxkkQ+5/O9XrAtPXA0NJLhaOz7yycDzVomu6Fc2qFyq35cgsZSDy1zluhepc3z06vZ9U5i0IqGqVHof0LqNoSFSu8WahOowj1hbiV9dutQp3ceO4lr6p+NUZKwkRbwBi8JIebmhX404Hvh3s7o3sx/5wEh2E3WgOuHBmw4DoLgvj9xVbFWMoG5+2gfwb8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. One evaluation in base 2^3840 answers all
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 789 "dVJNb9QwEL3vr3hHp40WWhBUlRYJUDkgIXHiUpXIiSfYWjtOY4duutobF34Adw78sv4SxtnN7lZqb5558/HeGyuq4cyKFAShhkJAxCUefv3JcLmYAbUM8b1iuPKulVX84P0ShJCh7hussHjHRc+U1YjbsmEqA1p/R12AOP/+6uL1ywyik0PgdhuIpw1QUyp2/ZSZKWZpmtBSFb+mfoh7SJQHorhq1Lw2ZBXSWNxDyNO3J2WGF3C9jQaizGU2i5p8R24ruaDbp1Tv/DgAi5F65ZuKmtjJSEfsk9yOQjhuGAmVA3cF41r4xg64HofmyaZCKpUnibw/P5qaH2btn4Vf5rvtrjQNffQhjskp7ksKN3tZO4+SsLVlJZ9Mg4sNhE6BxcPvv2DSa83RZ19usE7y9kZuxk1CBw6/SWvUFxmWEIrayDm+uJ6fsWQdn8Rjws8T7hiXpyWv+4c3bMY49vH5thbzvNQDO/8p7da5RGYxfZXOVPTI4mcaJru7O1wf78mnM98wSCv+liBu7NnsQlrLH817V2jzQ4MdYg06iXCz/w=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Suppress repeated branch tests in the
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
def burst (e f d s t : ℕ) :=
  fastAdd (compactBook e s) fun x =>
    fastAdd (compactBook f t) fun y =>
      powers (2^3840) (sharp d false x y) (sharp d true x y)
theorem burst_eq (e f d s t : ℕ) (h : d = 1 ∨ d = 2) :
    burst e f d s t = mixed e f d s t := by
  rcases h with rfl|rfl <;>
    simp [burst,mixed,sharp,one_ray,two_ray,beams_eq,rays_eq]
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. The same coefficient lookup now supplies
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1230 "fVSxbtswEN39FTdSqSM0RlAUBpSiDdCmBVJ06lKkAiXRkWCSUknGsWF4CwJ3TIHuHfIP2fsp+pLekbZlx2m0SOTdvXt89yhXitoIBY2pcpGOTK1SVU1FAXMJQ3hfaXi9AFbSQkL78w+8jGBe4upTnS1gbsEBhwzX7c3vRQ/wYaXF5Vcuq+Kc2zGwQjQO92wEZXwUYdw9GXcUH1BcYZy/yLDdPbyKYOhhK20bkbsv9bUwwAJHxKMakPGES/AQRCYJp/HoeymBbgLZDGHNNXxbAafiB+AxkQjyK1V/A3GBebaRlcO3FlMMCkhOPKeSTwSceWkSOCZUFCwOOT7BXmXWgfTfYspzBywIXY8hXfVCPlHsDNcWWCaFLo63A3am1LpxcgJmJHs8y4yYwDlJ8I7rMfXFaUB7+4um8L93rxAj4FL6OuS8Uz+60lBCEAjbPJKXtn25EdwPDamebkPQ1IIn8Et6iYvgCRxfgvw/ahe7+jNHAdrlHeK1yyUInddF6NMHdng0bG/uo++dX+KcmwIOvHpU5R5VDZ6ocjtVWHd7x3atc7o+aDDLAQ5JKW5muFlsm7VDjKKeW10TEiBVXoHuFjCywIe6LmgKZfTM1fGk5t2F2Tc763TzyZ3im9GVKzMHlRNwGJmFnN3Qtss3OP0unZzNm0bOIK/1pXlrLrs5UZkYVVqQPKmPk/m8USwZFF3yJt0HYCkq+vcheq7ekbvX9URufbT+3l8I1WOrgdOdOSNH0mx29gaIhz8PddH7Bw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Evaluate the joint and first prices once
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 2466 "lVbJbtxGEL3rK+pISoSiGQxiaWw6cCQngg1dfBXGRM+wepphs1shqVnk5BYE9jEBcs/BB3+XviTVC5dZJEwgQCS7X23vVZWUIoeCVdWbGoI5jOHxj3/g8c+/zTOEIIcaVrB25yGM4yOAx89/QUG/P0PJ1BzhRWSP1MYR4QCCtyo95RnKFM7PIcg4gV6RbS1QkVuUFcKaohQnL45VGMIxLJi8R0plDiZyAeoopfymTOWYQnBJedxkK0x/pINwf74InCwlMJhCupE3hc8hhoENb/PjupwhBCWy9IZVeQWXEJxFGDbmIfB7k2j8+kk4Rmdb8DXBG0ZdGUQg2dtq97vgWy4edlw8wMMRpa1LLDwbCf76HAG+8E+S3n7KFJz/DoEwHxIev/wLZ6Gt6FOPJQMo6JWdTAnyFb4nbwLpAIm0cxL3m327cJaB4HSVW2cDG5+3MG5hMLZArx2T0ipn6/EanZLaXqcYqvtprWsmfcm7kHEMU8NjuYRb53RCX9WdzGp6KlzVIPJGKsEWCNeU4c9ap+/01OtqfUCVFXdw628igZPO5H3fxGr7nIlJ5QNLs9Wp1ZUkibY+jdBJYZW+BuJfFP2j9+6oc9aREDn5/RXyTCFRVCQzreYllFzaRikgMa2ye6HcxQ+J02CdzFiFFQhF9bkZfPXytatKK7mG21+orIwnd5pAeSSU+ajLezRPzqh1J4eQbFt5P2MRNYzIn+RtlygH7aXYI8dnq3BusnVURVmNSYWST+zOmOmi0OqNqpZYHrY5ml0BN6wus5Wpw1DpOtG3qSlcYg0LCKSr1LX3pW3aQN8RgZQHUK91H8RJu5HIfvhxcHFGuy5Y0OScwPB4AUN6jug5CuE7CirlFS1Ih2+mfoZlndEuTRNX2fM1WO4uGxOX3AYj/XkM29nKVF1qW7HQlLNo6hakx5EX3O6ErtB26jeOLlqXpLbvPX06gGVWk6/fhG0/0wZiYl9TnGUptiG2d0tH5W44vhXO1SDyjRaNTfhh23xt70yA1XDdT/P6wBzfUgc0uzXc2q1dY5gtbchP6If+wKbjmFY8YYNK6GW3as3A6ALnLDT0Ct4EuSKnT8q22ZnAHGL7oiPG9a3vamnWw77dfFgPO2/LDW9bG/xQRzNh/2X4X1MBsTXtzdLSWy291XLfLLVr1pBv4sRg7HipC9JzAAHJ4FQOI48ZWsywwQw3MD4JDx1Z6KiBjvrQif/DdWVecMVmdW+gif9Wtj1z9x8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. The last-leaf score only emits five positions.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
proof_archive 1410 "jVM9b9swEN39K26UUcFwnDRAgqpAasRbOrRjYBCMdIpoU5JL0rHSpltRoGuB7v1t/iW9o2RKDoKgi/RI3cd7704Z5uDk/ee0NgiXsP/xB/Y/f/N7BPAEU0jew9TDE4azmcczxhcenjI89/CM4ZmHguHpKKPqqTRGoYVItfXHcJmAgiSh1KenFp0FdB7QRUDU1BVIBEvYSJUJ68l+W7X1vkNUMJzCO1hR8b5h0EXXCTizRW5990gMS+nSAlawU67ohdYl3stOLItkdSyL9Lx5ywEm14FKvXVWZShy9UBkXE/GDTg42P/661uPIVpDA4/BBOrDPKy9cv0E1pTBQQkROnAtJDW4hqiEKiTDg9RbfJ7JEcNMALOD2y506S/sRivnUYWNg4JU+VPXZsG5A5MjW9Q7b20pG18/N3UJ2ok6F90ToZicQKRRUAwdc0fjF+NxV5cpFJPZZLYE6WDR3WIjU+fNWownqFXZc+p8Jq6q3EBd6Ue4bX2Kr+Nyq8VXNHVst6VI68o6f1yGsfBJ3Mlqjdn/TWVOH25Ug9kHSvJTQshBg4Q7yI6n1ZWdD13nYBfCh+4P6LeJ8SeZqWaS1yZFgV/iow0qXKwcCos6X/r/xm6ksfgSv7AEN9IZ1XDDfFt1TDoePFWVDxSTPxWkdVnW1VVld2hektEmo6a+0+BoS4QIv8alWy5PeU71kld6HQwi0jzvQetRuy5tHV7Yw7oeL0ZY3aHHw37xcAuKfmlklrXgo3QTH5Oph+VzpSkad+TznC5UrqjWQEXUqZVae0tgPQ7KehFkG+to1z091BEtWf5PRv8A"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Apply the same two-column inequality
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open Radix Flow
open ShrincsGolfCandidate.CodeW
open Paired.Line.Late (scope prob net units finalRule finalInvariant)
open Paired.Line.Late.Rear (tagScore sparse sparse_cert allMixed)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U q n d k : ℕ} [NeZero U] {g : Laws}
proof_archive 1611 "nVRNb9NAEL3nV8ytdokMtqpAKwJCPRQkEFWgaisE1sae2I43u856naRF3BAqNy5cOCPB78ovYXZtJ2lKEaAe6tn5fu9NYhyBqsRrNuQIzhRyOIDlx68uOAl9PWfz0oWDfgeAxTMmIhzIeQkmLAFnyEQOTlkwVSIwzl9kC4whd92OTlEqnMAoE4yHClksKw1OWtmaAr0B2Qgn1IZP6S2A5efvMCUzNebUmsEDl/oCvZmhcuiDD8urn/YrMKFUtiTPU/v/hBqDM2M8i+ltUHEszZR1ifdn9VofKIu+jlmmMDareAmjWRV1pHxwVkjUG/ZcanVGANgiAyw4u/AiyauJoPjpzQwTP6oEjKH/CHp7sAsJajiDsUeDEY4wvKBSKZshHBqzxi6MUGnIW8+p8ayaTQqOmmA9BIfQzMo0TBStSDhZ/MNESnK6YDd32xpHtOURxb3M4f7+7/ZqZwFQc3jT+rtlKufQ6+/dCcgNasS7G7y/tfG4YJGGgkU5xqHMIaz/yEeb40LDuFMXXX76AqnJqTMiKRL1RJFuDEKLGqHdBZHW7GpkEirqbwMyE2D1Y7gkU7PkVUSqqhklKZFyDAo25pmYMZUxoWnDVSCQcGqRnBIg421Zllz+vyalwA3p+RSl53LjJbghRp+AX179aKxgJU1tpfnNSNN83rN9tGkbW/MhxMYoyNDW54gDinfvxittn8PlX+jbv6YDf63v5sp2bs0MrmUGbeZ5i4W5z0s7m8IIs0KDgJhkf96ejnNZjxy88/d7NvCYqh/yrPAmcoJEm1NGskB7VSPGSyKvUHJIu9L96LVcFRJ32F5HzeNQViJeC8IwY7hwNo/LELRpB83ot5/UVnpzYJ7/b4nBKpEEQfwSp8TkY3MtUcpEgg1uzUKcaTwRmS4tEAbELcrcbSbc5ti2C3Sv//Suz8XLBDeH7VqgmqUg7dq1/pCk6iSDbLMQpDvr65Z55xc="
end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
-- 2026-12-18, Kasimir. Dispatch all three paired price computations
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 679 "dZFNbsIwEIX3OcVbJlJUFcqiogpSWVRsegJEkUNsEeH8YDsi2XfRC/QOPRcn6diOgbaqrCi253szb8YFFyhKbVhtEHMIaBjMcX7/TDDPIkAwbZ6LAvGuqVq2M8umOYBDJxBdjR7ZgqB/MAHjsSFgQNucuNKIp28Pj7P7BDEzL02ncOzKHSmY1JyyDr8DRnX+PjJ73iheBddbfvxr3NUKbYVghqrseeHOM49nyAdidVm1aGo5YD2KUoemggxsFRvSnLNKU6mUDva/iQoaHDOSaSr6auElqw82o+13D+lL2q5LQaeMSpLz+uJqfzehb2oxYrhtewQnOH98ud3US/JO6atA3kp8Rz9DYUDOnR3PfDSagUnpvF46J7O8N8EvXagT1o5OA7uxA2plaaMjnC2gu5w8ySfwnl779jG2fgV6fPiQYbxd2Rxe6rq7EdJaXUHClJDRNw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. For the split at leaf four the two owner
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1578 "jVRNbxoxEL3nV8xxF9wIIpRISESCVD1Uag+06gWRldn1sm7YNbW9fCjKrYrSW1up9/42fkmfvbBLUKSGA2uP570Zv5mxzYTSIicjNzaLTJnT/ZBG1KfP26V4oMk7WVisaDht1qMpBSlchrR7/E27739CCubYj5p9/4zwC3ZPv6hk5D4r5kAltWlOq/D2MqSB9yF/KvH/RJoXc0FXjD5yex5nShlBlzhr1UyO4ZZkeDCBFXQwBZdvZIi4A5ptwWtkviRVLLY04UkSLdWaeU5ubCSTKTz0miYmU2sg+y7ldpcGdAU06XThHGJVrKJFZmhw7RMVhRWaJhesnPq9JyjzKFZ5XhMe7flyifCVpZhrRwsrJNQKV4r2iLxcRNwYFVPw/NIh81icM3JO2PyPtaxZd48/qWZmr4SvKrgs5meJSInr/AtflIKCMWpbVTkhW683WN2UM+FEB258e4WirIEeWrIauA2cE9R73NhTvjDNQSBTfAfUIZuJgrok3GknPIT/hG48Ci7IeGBxsPi4KUo6TBIKoPuSx3ak1B3BFYC0LBBrcN1cZUzuBhv0S1FF+apkIZKhzo2LJNBfprmi539Nd+5zdQQO3nluTGEy1Kta9MzuBw7Hkclkal1gTjOKkVv/eHrQtEIbEAS8PcN14naCoaEggNSt2Anb4vjvhk5KZ/Nit2b474SYsHoYXEdUZPu+RuG7h1If8qmUiMS3I8nvM6zeq9kD3deyPFCAmegTBJXJB27u0BViaWGD5Nl5N6wmP7Mv+ljnc3G44ZH6Y4d1Z17BgcsyxsRpbl3VfHG1MEYktV+PPN0LE9/QsqoIzDVJhIeA7ZsE12RHEVhDXy8jdcd8kjDMwHejjPXGwx6tb1gitYhtjyLC5TLL6qpOTx6hfQcymUZuONzXDwOr3qCef4No9+MvugdvUCJimQhPss1zfMQGaR+90r65y5PmxiBBKiQGaQLL9VzYt3IurdesDMN9bRx0dQJ1alZQewq9wHsN6D8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Dispatch the separated sums through the
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 880 "bZLBTtwwEIbv+xT/MVncVaARtCul0tJbBVVFpV4Qu/LGDnETx8F2xCLErQeuPfQFeZKOs2wSCS7WaOb3zPePLWQBbvWFMVXXItJY4tyYOka0o/Brt5UU2jErKHz58y/GMpsBL89/0dL5DMubW4mUoVV5BY0dIlXAwpeyQQJZO4nPLGFJTBdSzFErvaV2R22MdCb2FD+syiWiK0g4CDSHWROAfmzBnV8JgSg3uuW5p1IV7pCy6BqanX0hFajT+mw+uvO2k1S01PoIV5NCwQPeoRLABTKi7uGP9/BJHK+buCdtubIT1IJg/Zu1qMlazhi+c7/IS2Oo0ynV5qPdvduEkpFfeOn8ufI0DfPewkRW0JQU0ekHRT7dRDojTmOlRiVbv7HG+PfA+nYj+ijI8NuoRoqV1W6SXmbYPtAlp3QL09QPuB5us/EGI8KfnWYHUDasNUS/eN1Jdq+a25VnPYHmrrqQvGB551n4LOyuo3Mj724GH0FPCTyWRP/NbJ/wODh5QlQ6CqmzEpfUjD4R2aYcPX+5OI73L1/6dzU+aE7ebiM6WX/8lCZ9h6B4XQz3NXcoae3Tjdh7XPcVYmS8ri/VTgqmwxkywyu8bik42YCGl/5m9h8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Substitute the smaller evaluation wherever
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
def wings : MixedBank := fun h l s t =>
  if l = 4 ∧ (h.1 = 0 ∨ h.1 = 8 ∨ h.1 = 9) ∧ (h.2 = 0 ∨ h.2 = 8 ∨ h.2 = 9) ∧
      s ∈ encoded h.1 ∧ t ∈ encoded h.2 then
    pairPrice (2^3840) h.1 h.2 s t
  else atlas h l s t
theorem wings_eq : wings = allMixed := by
  rw [← atlas_eq]
  funext h l s t
  rw [wings]
  split
  next H =>
    obtain ⟨rfl,a,b,c,d⟩ := H
    exact wing_eq (h:=h) (encoded_ok a c) (encoded_ok b d)
  next => rfl
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Share the numeric table lookups and
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Pair54.Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 992 "dVLBattAEL37K95RBhEaN4diUCHpJYeWQOgtpGGlXVUiK62iXcVSzqX02Ev/od/lL+nsrLS2E4oxrMdv5r15b6Qq0SshP9etQtJgiytj9BrJiAkv9HP/488a22wFlKYvFEaUQwuB7ONcmLiQHwovXCh84Wmoi0c0BM9RrFylTK+ayPegnoggsmczfJshnzzf0KrRUTdLoYKtmw6m1RPulqb0Vsh6PGNiGne/krRPoxqDRB7Eoy4haf45SAKJdzdEF3mVtopqX3cm1njMs9CDOprDlmzxacjViSMJ80mUwg8i0Dpa9Abj+uEIwqZ1Zqd6i2Tz7f2Hi3dr7xXTW0dmSSQKXryFOw1DWHcp6e/CNJ0oHKX2CAUbBo+B+z+wEi7AJs8f1pReVUwocPt83tInFb2Cm/tff/m1IVFMN2s+9GRo6vGksqTb73C3//kb+dBb55ke4qe6Pw07TE1Z6KvAU+9renRQKc9LbSX6LlxDIYpKkeQvXsiVaPnA/PYVdNDoraIL0XEn/9qEW5k3qs7O6buZO/hidnX73S5DonPMFg47EGcQWjP368NeWoMXjE55qF9jaWIrOl17GHdd+8zUSFkepXTw7nrBEaov9eof"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. An owner cannot be below all three
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1920 "pVTLattAFN3nK+6uEjbCdmjrpE2hpRQH2oaA6SYEMY5H0iiSRsyM7KYPSNMunA/oOl0UmkL23edT9CW9MyNLspPQQA2253XvnHvuOaMiygVNQQmWJ9SXRQofKWxD+e37Z3AiPaSwA0MoF5dmtOWCU+DqK5bB4OEjF7Y3AD9TFjL1XOGRAnrQWZn31+YDTIOJd2BygrGCzqhQUOjhEZFUAt46ZyoCESSf8AtPnzyDKT1iUwqdYyoymmyoCnbAhFR+SHJw8grUEAFGepJDef4DekuE5eIrxNWZzS6QUMAmxN6MJAg4N//l4hdcX9kdx2x1+m69uwY4x+EdqDKu/CKbUqG5DP7FZqRPBPVyYJYNZCR61qa6XaMt6vqqXJxiWeVigWByFUl43AUeBFTQ6aZh24LHI+c/6y4EmDeuC2KZEhxGOIrIjMKuBmyy1mTFFT3NJTa4IgAjJyd+1TxL/Q70cPX6D8hiIi1ZVfoxUrvMjGWsKMPe00HF3EC70oI62chUMQIfnF2I3WpLsjQnwLPkBA6WXHTxQp3D/0AF72KPuyzwlSjoIRSSZSGmajBG5dnpGrTerbB6+vqxqbUJ/bIW2r81tG9D+yuhZ2uhg1tDBzZ00Aot9FLLxKi1otle28McZo+nNCS2TXyiCHakvLiMu7oE/XNWXvzWoY3Jcmxvk3X04Cb5Yt6iHBnOuTSU6HFGQ1PjIRCFweY8fU+OFDimOn/C0TUGHoov9ph8rVxPmynUl9X2Sok89rHFXEo2SejKgyVx+I4kbPoGD2HeSq4u0MpSKR54wXmy/ow5ovV+zHG8N8/QwFohjdkSPofUNEa0c89rYVYKR5tjcHiC/dIJMMaREQvUXkYxcu56fW9gBF2ZvtLtvYO2KvtZy6XmhdSih4NlisMVXzfuXD5BlTtJnqNJmvdqrO/EIof1czQ01wWCp+CxLNGPsrsObICE3MBqhW0xxBC13LVvZVMvGuTWrYqIkKqXWg3diDYWRcHst/Sy7ylBMgnOW6I8bWgfZeC7d9YUSaROUMmTGcWjgUIi/reKcXy/MpbCt1WM41YZOPkL"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. For excluded_owner cells only the packed degree
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 762 "vVJLahtBEN3rFG8pgRG2gpQgkA0JBGEweJWNMM18Su7G/Rl39XikKN5lkQvkDrlB9jmKT+KatmxEMF56oOH1q1fVVa8maQqRHGhT2bamWoXOU8ROY47zUN5jx0iCH37+vsdQs8BvhTX1RcE3GNbUJOF4BD0+GQ0g31CnVzWp10xGGC4lzFjgIx5+/ZHagoR1wn4Owe6LWLl+NR6fJNTibn+bTGcjzLMit3kZTUVw0DiGPezm4NE+eyHx+QLlVlKLprFbcOsU3arvFINwxqcY0EEJjrQ2nmDWytM11q2H7rA4xVkOVgUTY4nOJI24tj/kCP/vrxhYVAlORlbGNYHZlJYgPThp4ViK62588qZUKOnVPkkng7TfTBU8p8In1Se8/2IONvHkvDMbqvuyfRrs+K6w4CyfTacfZi9Gs8yG4MXsVU4Rv49klorE7CKRYNdEYqb6Bapw0+NSFvAlcMr3/OYz2ZbEWS0G9vVqEykjKDFOhtHp6L8/OZNYXj13tGpCR5GvBo8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Skip any two masks whose sibling
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1350 "jVNNT9tAEL3nV8zRVq0ogEAVUlqVlgpV/Tr1gsDa2Gt2wfa6u+sYSpHatAf+QM8cSyXuvfNT8kv6dm1HBlqpShTNx9uZN28mKc9IyJQbCgxVtE3L7z9C2p6OiJaX3+gYkZeypI2IjsdzliN4SSmvrDBk4PwkdqRpo0tOUMHFbm/aaODDj9ZClxnJ0lhWJvxuJ3rBE5myWY54SwRZx4BmZyBRl5nK05YiXFlmXMd9pVEK9omac81TV9VSem+CL76Tm+BxRH35oPJsDw8PaRICdN1l7DCThncID0sPKffdPeIB7S77kLgVXGlekBGqiXPV0Lkh3ja4gA4G5geWy/QNMycU9IKHxEPUIgoKAHaUykMK6m7A9c0teLofF3YD+11Tck1W1/3LPQRXQjTjNXz6kbWzQjfg7Y3jVIBSTXrYv1lNKEurFQlYamYZOi6vro8jge9y8dX9LJZXvxx6DxDB5px2nBegcCwzHJ3xtQtqwnFRkaAYRyTNawu4bmi/UjmPElY9s5HM4koZQu3eci1gl/zI2YsDYpZ28JCfssTSW2bHpbJxbuNPHCRj5HrBu43EhRP2XGDWV2p24eS3/yG/GK91Mgr7V4x1mHVonw/24CQf3knudaZtX6mQpwijsHvYpjxoSlubmxtbK729hLv3Nj8f7r6th324lb/XEodbQNcJ5cMRBkzd+ynyfQsiVlX5GZm6iPlHr52PtqtuKPae5pksOXXyZ3VJoqHpE3rapRNmcFx75G+LGmkFic/C525/dxtanT2IFOAxQXXA8ORfOAvcHJN0uHXgjMTdqBKE972I4BwlCv8u0GUWx6OKSnNjeLoyY3Xi7BkGeK6M9b7v2AfrGTceje6uXio19xaOKHdshY12D/rmONKGa3Mw+gM="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Replace masked-out entries by their
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 679 "lVJLTsMwFNz3FLNspaiCoBaoSBessmFPhVDlxi9y1MSB2PQjcYDeokvKCdhzlJ6EZydpqyIhkWwm783Mex5HUgpbZUVBEiM8ZCuS90LPMYqQvmkoSBhYROMOkKXoGkS4xn6zc8UGJeWCKqqJsselD1bd4cYhlrmnq/qXzL/w/BrfnODbWsWs8IQVnrDCA6txNIw3IJ2Ukkc7G+dgz6ohrCKN4WBwNWQh5YaQiERRe7IO98uKijaEKb1yDm0iEUSe+1BcILM1W3AqtLIHOVAt8dTwA2/NFkEre2aCeckzR/S6uI4SKGdWZBr77S4OlAxEMAuSgPbbTzcp9hQlFoRH990caFrOIZAcm5Oz5gzkm2ZdFB5UiTBkeOoyswrxO7++/v0FWonE8t1pY4W200KYOV/AKFI9njlBt5/pHHHPbSh5Q97sH8rqb6X/X34Jj3wfgM8rGqNK884P"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. For the other split in the last pair,
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 2232 "pVXNbhNBDL73KXzcSKtVEw5AIUWASnuoUFWEhFRV0ezuJJlmdmc7+9OEY4UQRzhw7hF4Au48Sp4E2zP5Id22aukhnbU99mf7syeVQ6hMJTQEFnZgL0+Pay3hHCpbyw4EExTOP33H0xme3qgcHj/FD+XFW4B/wRS/3lWikhCQxXkHLQqUHY1Fib46sNNHQy0raPAIgZwWppTzy8ulfVTOsgwKtJp/+QYa7x5K0cgyBClsLlOwMIEzUDCFJuqiQRP1tqqxNFZmDv9Ant+QwntYJVHi6ZUx2gNvzak1nx2+YCMEZcVIAjktPaI+1JkUOQTLfANX0iVoqgDEM/RhL+DEI1z4OkVxYvJmYMcl9HfZZP75q3OKadWqaStZ6PSFNSl5EEWhZ/4OehtZlKm8sgY++rCpFRcD0pO5lUOVy3V7GNY5VATgxQANSpUVYHL0ecLJhHsEhPs04Fju93QrRQblclp9aOcBdhyOjdZcFu3r/cRTQqSNyBMJ3R6WMQh0iG3t4E8X/7HjxNR5VbZ7ruGab0cadA5v6yyWtlwxT1ALfDwqI4esvTImpUsChaCjLjHx6uehamRUmKLWolImR+V2eF3WDZkcmwqBik1Z3CIT6LTVQbAO9xHaNZ2W+DHKsJdCHyhKpEH0vfnVr+V0uBLyeLRV0aBs35q64CLeVlPGKDLXEWrXTWMcmLAOG/yiQe0vekiFbWi0+2CHmrs7Yiir6dzEsoakDfomm9QQ560PXcDUc8hUmuIaGAqNM2kQi2NYjeQievGhR3tAksE/1oGJeqFh/fLW6gYhL1Uqy3Xoy8Xyv1V+OF8Tk8U007iY3HbDerQUAbPAJftjoaIlyRpBm5UvgisgE+1AjcbRa5GMZXQklJVpVEmbEd2wzm0E5Wpud5YIuMcTMAhzSkA5tsWtvk+KGBXMWJjcMzS5cFX2nF+FXjCfm8TEf1CfXAp3TgT1o7j1WfPz4OYnqfjlmELB41Fg6n1PJyc3qznhFyOeDRJ8VkoYUxZMcJT++Q1lHZeVr9vatsYIIa36I6sSGbLnkJoQLooequGAun7qAPG7wS/ASzti8AsidQGTfP5s19vgNfdQkIhG2KG4Z+RcjjCTO2NP7oj9Fw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. The two rear labels draw on disjoint
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 1885 "pVRLa9tAEL7nV8xxFYzBpofiVgk5xOfQXgohiLW9eoC0UvSwpYRACaG010Ip9JIeemgh997Tf6Jf0m9WazuNnTSlGKzZ2Zlvv3mWoUpzlZCSedx4sqRzTTU1NKL26tMFnUtI40jTswsSIWRdkiZpTNoP32jgQNeQC8XIpUmzQ/jzpqkuc0kKp3xBx7rsRb6nVUDqhPBECH2RxVFpDvTyxR6liQrkTmnJFCqTuSwV8xFAptclTiSYyKnjkKige5XGMU4kYkvxOeSQDzGofaWqP+Cfg8eIRGSN2MHEoeryDVhXsI7WodzeyNlc6qlqLy9pMDQG9noVYITgUgojiKGcKzqEn+DXhhQ5+MxljITE5jtyzfOr7Ao9cgdDcJAjt4a5yYVBGW9FsUE8EYspqVpOkdXYZKuPKEkc9osmSfooiS5o7Dg7M+XDbhpKHajtCc6YjTlR++4jHZRp4tCvzxs6p2MlhF9pJMrdo8hH0pYpQ0E1Zf0BFCouFESOrteV5FGX4doF3uC87I0lb69cRNP/Z9+ldJmLmsQdOXNQgWxVd5llcUNHeTozaeW2RQgsRubAjS8LVZDC8+uA+KqIkoyOl9A9dWJKUCyichpuDWFEh6dVNO8fqTxBdp9eifb6+zqC3hbR5m1T0V7/2BzAWS4XTLDZoNjVkEepff+Woh5MlhEzp9ubej1XwqdgW0lYaq++LLF8CyZp0iNhYes/YCV3DE242/noQ+Hif7KECLZBNI9BBAYiAIRthipRUm9yNe0653b18dmFxxztYTwe9PFh98BVsGqrWJUYfnH2DxMH4DOMBZPA984ecrvnPMXNQ8I2WO3QmFex8iMNs1O7Cfa9e6th3+M03v6kSvtpPDNO3QbvUDO0/onRmX5ONcbBXmHjF+VJ573tnTWAl1Qx+AddxaztCiTIeaYwdMjzvmdMbAf790bTxr+h5ORk9hJrxM4370QDf5AHvNoFeO6CrGPazsOv20aKH540mwPr2Epzi/3VPOQruPwG"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. Only owners and their joined visitors affect
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 1548 "xVS7btswFN39FWekAEGo06Vw4BZeOhXo0DEIBFqiTAYSqVCU5CAJ0KEI2q0o2tlLh+QLuvdT9CW9lCzEjhO0Q4BOoi7PfZ7Dm4oMi5UVogJbY4YPjjsB9lZpnAcBWIOWrP0vuptvWDhTBJjNJ0D3+SNUiDUUui8/Me3vG/qbk4+aOCmMFQWkyEuR4vIg+jUuH4t+DSbOybqtak0h24DSAczsgf3piErMt9ZXdD6Dpb/u0w+qsfeppGn1wsHA2Vr00XJ4lI9wcNluL2dzLC/I3yrtrAHrNrcqlOtQdpu7q6zOc1/Q718Qa544RErnGCHLC9gWJ93NV1AbCmxrkOvTY6QiUakI6DR4+nhDJKtW0vUVDylLyBIcy95klo5Tg7tV+BJ9IfvAIepTpfQl7CQeGaqE0PHKM/NcJL23qbDVjoxqjx2k06MKlaa5GMZuyJ3VYRP00R+5aYOHhFCHMkxMM4zPikxp4Y1v4jCrNVEozzB/PUqPKjXREepoSjcxGDn2kGDrnvCKepBolZP0udob9AHR8iFhB0NPJNcrmiC9giCaRg3P6UnEx/9GhuchVln2/7n4/iQX/vFvbu9l4weMOrw3MM8C9ehJYEO7QVRdFJSTgLvtSuViAjxHsw/7eqcaEZWmrHPulNFgPG24TgSmL8cuA7wgav4KbHvgqEFeljmRbPTKLuzK11cJFyXcphMvBke7j/aOKkoYTcCTQhRxpnInbOiPtVZN6Ecac52G21QxLSJhfUK/L8Y1MRnFRci4Txj3soMfr1R+ujtyo129o7d6OA1Esn0tjneDJAd+1OnkDw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. Condition on the two rear hit counts to
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 1509 "tVQ9jxMxEO3zKx7NaTeKTkR0BzkpKaiQyEF5Oq2cXW/WF6+98X4k6SgQOlokGmokGnr6+yn5JYy9XwE2dKeVIns8b/zem3EiHiMRRQ5vjyu8L1jB4b0WClvfh1dSbF7olJYVLV0cx09fmuDVbAS8ERW/zHRWSlYIreCxqGIq5Ji+wJ5KTCqq9HwU0UVRScWXVGhpdNaUP378agtBxFiiSLjCO87MZajzAiW4zHkDzkVEaBYWdB/hFlpLf5h1dwOxAzxN27cm4iYfVqZaFsMa6exbrVQ0Vu2JWIUZlOPrLqGjhpmT0Ag9PvxAKqJIUthQSPeGqFralNCNRgJqw1OnM5A6ZPJJ1dbZDKsBzV5i89eGcyuWcsgGl+960JDaU780OaEoYXbmZGU7uzoQtlSxlpFLox3LMnkg04JQq7WhwOMvmB1urb2T9ifgWyR3/eGadAcijvtgLDvX0lIWwhb1Nl078964jPR1Yydw3w2ekxXqdCUUxwZkmu1dBuHXqy3ufcxcFtlFbY546AZxQ6KnPi4uCON6Pq0b2cHH/wU9+xflrmr9Wh2CkOXkf2L1OBxevbxGHczdOhdphtuG/EQbwVUxSTZ37rlk2jTP8QlfjHsWZcqZahJPh2hwJPw/55xV3LA1UZljcUrxMEjy5m+a2TDRqqfa97rG2Mk+PnyAnNAdEsfP38lYS/rx577dt2NxTlhcKuwwu66Hft6JExQd18EFVb8hehVdv2sHqG3JKWLcRU8hztecZ8zYmY8M28F6kiCgzzv5hwj6zz97MPoN"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. Only the two actual hit counts survive
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 2012 "xVVLbtswEN37FJNNILWC0WzTOkC66CrIr8sgICSRjuhIIkNRVlR0WRTZtkDPkCN036P4JH2kZNmJ82k2TbIwOZw38+bNjB0niRFzOla5TFvandDi2y9afP85fB5pK1VJH5XKR1xMqRK5SO0BBZe065xCChKc3Hvo8FsBF6nkwjlMaCek7W1KwjXo6YugWz1WG8Xr1O7bdbTBqWOOyzWBP322sUWAT7KkqxDWYzpxTkbpcET4CxRpGI4MF6Za86tpDvO+VQUukmZDjgYn7+XV6Bx2J4hVxDbNyJBzbqTNYPpKpSoFTfbonb9VqhCUuHvly1pqdwlF6JqOSVENfENv7jicdg4tqGvQQngvwUzJ8r+U/2jJubCgi05l0lYooAazzjobrC0iNS+VJ1VFIvGEuingtXDEFze3VEjOc0HWwKSQMKijBnRlVwz1vicbvho0grn3nYUjmwllREGJqksuOANPp9emWvUzGvisq9qR9oZMXF4gxtXbHT/DSQsn09BZIQrm3yIHiA7kXIy10nUeu306h5e4jlNLh7Ed55ZVdZoyNWWoIAjS2HCcWF3KObFwbBGo65ZttRj75ynI4SkXq/qMsDFU5K82Ix6+2tRLtN+ldAlcTBcgWMkX9hc/MSHknPRd7Qb9IXQzSFzJQpMq85bOhoSRBzpp07gSFfBPZLs/kmaa3x1KTyZpWRcrQ73+W4k+vN/r4yf+7Jmc9RMcuT2O+j3vP0+jLFJGCkdt2SodGyvdILDX3erRc3ove7K4+YFVvjfwkTfPNs1Pz4D/SrizLFVdMHHFKlleYOyxBtgeYvh5WNvYrouuu39+/zOo6/a5LwKwbuWCYVHYQ//huGqLYgmBNEaBMKNs1mtRl1OV81WRvbnSOTKuRsKPwqHw0QDumXfxpIsnPTDWGlPcF/NFGOWtQ9rRoxmfzifPR38B"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. Only the two actual hit counts survive
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 1055 "vVO7TuNAFO3zFaeMwULQRgorClAKJAKUKLIm9hiPY884M2MSSxRbrFAod6X9gy33K/gUfwl3xgnPRKIibnKPzz3nvpzwFCZjmqM/wwDtr78B+pr+jVUh4oaCJRoKry2zxDkTEvOA0DEuHUmrKuiBfn2FioALnXBt3vBq3BF8YlVJgUC+8RgMKa1kNs6g4fCFsBlB95BKcgyPcegjo0qOqYsrpa1QEn3DCx7bc8wwDbDEGAo1Sex9ZFx1jIYqraiKvJdQr1ZZVphvaNY32K5+U2XtagXN5C1JzvePgtDD+We428OMBuLKcKbOx4nSgHo240rzsusg+qaddbzMuax+oghJt0D7+A9HaB/+4On/chNTx55cl5zJtZjnrHefKyHttuYCDH0iNrvZNoDBENOGaJqngs7jdH5gaXRUtLeLYiVvNdJaYuFPhdEhuFOIdrpiEeBH5BQXuOmMw07L1OXk1YmitbpOC+8gEDmPl+SvZeVvsmqZqiJBpVVSx/bEEhQzww1GNOcdX4MRZQUliwY3o9AvP3xp3djJ+2/Fz/NzxsTjfMliS28THrE7rhndX7TjyXrP"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. Translate each marked split into its
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 2101 "lVVNb9QwEL3vr5ijI0XR7l6AwiJBEe2hQlXhgFRVkZM4GzdOnOaLpMcKVZwRiGOPwO/gn+SXMHaS3SxJ2+Wy2djjN++9mXE85oOgDhMZkApquIYDeJ/TnAF5y2O4MgwgFBxcbT5/N/DxrogclmZwsJoBNHe/TnjJrEQmhaA5lzFUMDfHa4vRWj2xdo1riAowDp6bdCJ8bjrN3e+ZhyISKbhbv8qBrAcsm9uvijj8+QGvpRQo5hJ3lbInz/CFd7p00r30K9WC5VDi39649hxG4R73gXreB7oGjvA+lBaPz2i8ZpAHLIZMRkwxLA1rAXiWQSxjZsCq3bnUUZrNIHK5jdRSU74O8sNAchcjwp4akfjvKJVFgqxbopg/ROhFm1v2KYm0lia+WUtji4ckwyEaCoQzKYQCI6Iz7ekkMBFmiWgKr0ugFhAcd2XKIkgZTW13RLie8HpHxP0ktEUK9kgdr0FiQQRyam6/QcQ9T6DfaYHAQ69CkAbGkq3eUB3T5JdKGTg1Aju17dKMZRAoqq3OF89fQsajBGQsajjvM5sDeHMDawahyX1bEVBPn6InF1szVJidYpzNrh6z42EDAp5nE4IM0IqQuM9jKo55jkHKn/9R+KAYHZ36YiPKK5iNTUESxDtNZWLA+Rvmco86WInkQs3WSFyrQQ1J0vaRnu9jTGwdUjdg1inlKfOsnKWR0oEkq7a/5mpgMCUeJBP3z1QpMX3yr0ZEMIM9xGXcYxn2L03XO/2Ll2B/q1SPtHIrtYBRPU8YLVnWm6EzYUHUnSKh0EVb6R0AV0YOj5neJUo86Rpds9bTXUGBv82XnzszoHYI9Uoau6y5uYHFUgXqJjE6bOSme+meMARoZ2QQrxmsleJQU61ATOQezx+JWZV/VNDqwBYQRm2Ml1SXtWe3e3TigNHz3HRA+qnr5X7iLmYw7AHtuNm2rzm4p8Zd4MoizjO7/c4M22Cq9o9WevPpmLJ8JHSv4sx2Krm3VzhKrTQdPLwmJr1TlvwF"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. Apply the per-hit factorization at the
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
proof_archive 2361 "3VXNattAEL7nKea4AmESX0rTOiUtbXMopaQ5FEIQG2kkrbPalVcrW76GEOitFEqhp75F7+2b+Ek6u/qxE6eE3EJtbHZ2R6P5vm9mNsEUEsMXH/gSWAb78L4uztFUsLr+Cqurb/DnO7zUWgbALuiUdmg1pdUboeDJUzJEt70D9GENWR8ttwjMecwC8tC099bouiQTWA1zso+1lN6UZLxDPscqgP0JBZFooaQlMGxKXeHq8nKINaqWRUEBwzqcuxciNwoT8uRGCjTHtUSYQRbABUxBQAPlaA8k/Y93bI7aYOHBRuVjQMtyMiQluPr8E+rRnvsSBz5yL0k2INHgQkmY+POpFsrSGSu1FPHy0JJn68d4Mucq9rTtjWmjpjcpbOwnt3bvc0luO/mwcNsVWCGShFhNuawQNGXbuFzpIHOwL3xejfftIjgfZkSW21e5FrH3CWDu0HX7x1xd0C6hGY3bk7HT+3xJEXLiBo6IGHaf/EHLGEx67lwMk0oKUomiBK3kEk47IsO2UsKNQgmPQoURzsI8VNpGHiCZkTU1hu4v4ioJK5Fg5bxiXSvrV577sCe+P2jtM3r7+TKKeYUVnBAMniQnPCNlmEiBtb6eXUIfjIQiLjIEKk7V0VfpAl1t3vYluIBOA6UVBoTaO07pqd+/NgGfhCL1GM58QGx4bKFFEefcZE6PaF1Pdz/vyTiD588OPKMJDYmSJGA3annR9cXMd8+h1UUwHPv+ZV70cBGEcxLaR0lF4/r1UQwaEuRW9611sNoSBf9Fg7kx6ULvDiPQixARE4Zn+AjE8DHqArnqHt8oKJbWChYwOfjHSGSuLuewCKhFutkIXZVtz85+yAwdmsvtEdx2hFnAqQ/j2oHmELm2DeUOVtdf2gqJKmoppH7a/rIKS26IkojbXm0KEnRRMBUKW9BRrFVmYAD6IvIufhLmhhLc1HQDL03NCWzpvZ6Cba7DfXeTjojoyGWYmy6fVN6BW2G2xt1m/Ho2soarirIkUfv0K3uHcrv7q6sfQfAgvEedHpP75n9PQ7Ce/W6K029Eoyxv8T/sHnDP+7lPl4DvxrC9E9w1MMzEga2/"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. Average the common rear visitor sheet once
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {q k : ℕ}
proof_archive 1427 "rVTdihMxFL73Kb7LDJSCBRUHRmmLeyWyrHolZci2mZnsZn42k5m2iFfKonerIIKv45v0STzJpNNS6xZBSjPJ+cn5zjnfyUIkkIURep7xIhV4P8YEU4R4s67EB/oyNsavH5gEdp26dYLNl4/HFctMaPEAMOVZU6BCGJEdq4YP7W9QDUfBwB78x27IWBbtP1grkZiYXBBbe50okmmZZgdCk4lSixyVLGLeCs0pOZZQQhelUrjB5vYbNp9+BgjJH2BNLngB1mkDJASoRfQMXn4mC+80NmXe6ZdWn4BRCLJdBgEidxdweJkFdbkmZUZQ8MIenUksbhrZgu13gI3DqIvBJmF0GJdNO9no0eMg6JAnrnYOCpXJCudl0cYqq8ENBSONXuJdF7DS5WK2NdH3mtQyr1AWar1VkE9tZs6D1GLF53a3cAyqDS8MWEoFftXkl0LXvsLfHTHKUhH2a9KShHZXtLNpPHlKB+nFXTorOr023AhfdCorI2rgPOO1sNUMbZU3n79CkfSloIrWAyRyJRZIcY0rSKxsJeg/8usIO0LUTZ6T6Qmob7EDW9POiTuAR7Efxe2pJbhWUuiLRhF+pMFwy0cbpPaAoy1p+jzZtqp9VkHPo77DvnOmNFwRmwZ/6fLRBmuRyEKgb26qHa1La/08PhLlP1ze9Jdbl83t3f6A3uPX7kD5MTkxmK70hyxZaL485+s9npSEqB9gqN0InyKYdWyhfCIdXKLWrJ8MOnj89Bw5WIpeJzum9qb+Tfrzxt8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Prior
-- 2026-12-18, Kasimir. The opposite child removes one side of
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1221 "tVLBTtwwEL3vV8wxEVbEctnutnDYCsQB9dQbQpGzO6wtHAc5Buyeeuih/YCe4cCB/tZ+Scd2FLKAEAWaSHHmTebNzHuxAhuDNSyUPC/1hVKQ1TCDedOoHDIHnoL1j9/0Lhy9Olj/uoVpCEPGx3CSw2wEdBnkyyOpEWr6cJuyu/Sc7ULlKS34JcJ+oPv5HWzXg8WIU3QgNYy3U1x18Qd2T2mBF5dcEWEVzyE1wBIXcomwdYZGoyIIHV9YalfD+vrOscpDU+OKr6//BMAPgdEST6EVRuqzsPEMPl9UmHdn6JG5YswMWk4jTcEVOxRO8pHtpEulpcJT+4R4iSwTQbxi/EC+QEXQTYCShNx+vWqGQmbdZC6Pej7Kxy5DiYUh5n7a1KIXC1pZn8NxSjPhT/oqOazKNrfNiWATGUhf+XLBW2zhMK6Y2k3h08e9zWaHoVdEGq08HKe9WFyIKVpI6hUThgnJvnBb1FKX39A0/YTzaEWAFSaxg56epius4boFscl//0fXUNI974uNXAlLyCQ/eWhiSv2bi+4FLrreR5+/wkX3Rhf9Ixf9cy76d3MxOFiS7P/BxVg8gZJM/As="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. The constrained opposite digit forces
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1475 "pVQ9j9NAEO3zK6a0pSi6BIFEwCnCh1xAh2hOkbW2x97lnF1rd3OxhegQOlok6ruCAn4BPT8lv4RZfxAnhOPLLrzeeTPz5u2zU8wgLliK4FmYw+7tRx+8ilaPNjH6MA9AZGAnFo1dCgtTsBwlGK6FvIAKsDAI1Yg2lcZ1WymyWwWeOVHN47SsJrPJFHbvb+A+1R8BXV7LwEDl74Oud1xTPK6jhBk0EFK2GVB5+GABRqxLOG/yxy2rsUbLhByHY746IlYyoR2z4aT1nt2alkulCr8lxaujfrt3Hw7Ze9xl2yNIfQhpRnbvn/YDM/uCNNLI0mdCIqx7BSwpsFej9iH4GdpQ7qTh7BJhSR3+r+AQ0Jc+0n0wZBP89rWVXsmi7vUXWVQqgq8aBABWLLGdV6ICM0vNIrp517AxCjVtdAx9/7bCEvO2sN7C+XJ1iy1Gf0LugJoWOR9wo3MP/dHvmPTOWjNzgWlkMFEyhdcGsDXXm/boX7JCpM8JA16KpeUGjA/ObBsKPhUSZnfv9X4zh4PQWYCXkDVJI88ynaN9LHKKIGz8Ux+KkFYreDLwRUCmpt4mSpTSqZDMIk24Ae/VPJg6Y9SQYiJSpHo0qUttlVlSIq6jTBQWNYU07K4/ux3NZI7NxiB5zM3u+ot/rElBHhMy/0dR+n/DrxXoPqof8yfckeu6n0qBsyYjYeUdOOu81KKdK0xZCEtPiZWFGIJF07+RMnQ9HDK6dNSdSwxXW1fv6gr6GSDTiob/C93iRra9ITvGUaw2ZKZwMqOziug59ScF9tSCRYcuMNJZMfoO"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Group the projected book before crossing
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1592 "dVRNb9QwEL3vr5hjIlkrGtQCKwKiUFQhekLiUlWRE082ZpM4xM5+qOKGqnIDJM7lRvlb+SWMnWw23RZVW83ab97MvHlegSlUtfqEiUEBHoIGAzNov/7yYRZOABJVVDVqDZ5nQ56YY6UWQEB/WvAK0qaEFYQvwItzLpCyV9MDtpoGvj8xGaoai12BCD/v1fBSil43MUJ79bMvS1UBVijnGaV8aArwdh26ZB9SCB0KoL3+AQ2jg6G+l1g6atjweo7mjZxLQ3mN79uRIN5QZr2C84GUbWeM1IK1V9+hH9R264jsjGs746jK2vcviEjLogJV5hs4H3XM3kttrDwRfdjbpkyMVOXU8kYC04sJ/QONiSrFMfLCapLeUz7l2rwS4qHp+36cBA/AUmLSHWxj217yvEEIKGcz7KSrbke8zKjsOxV/gcuhhS/gZZrCjzyX4ozrBXgCK0NnxJtND3xX2svMgxhjMcF2k6M5KdPeuFFDSHiSIWTQfR+vxt0wmUaVIvnjDQhMJMk+I2wIB7T0WxcF+zvY1WLa0JyCWXkiLgQbm5DtNmwJakxlSdo2RUTp8xrqNHfqNRBZ/e5fLLuLlxFlZ3yJcAJeQe3R28g7l1mbRBWXtRsuoj9ac0EqUQNdl0BKNb2QexcGlv5wmCMXspwP8NG4brGswEIxnakVeMHM+af99ptUGnSzSqY818hOOuu57o55uaCWz+QaRReHbrYMRLcg6y+Z0jcSmiT/Q/um/YXwyOnfxU9H8TN/iwpGqGCECgZU/3o1xdeAZaIE+dbSWAazdxoAubZ0KdK+kxCeOEIzRIlaIm3b9S0cGo4ODx8fAdLU/3Eg8blbU8uisHW6uYcX0q0w7lTaKRYCz3Mn2mBZUg3XZiDoPDxkuJ+UvkhvOF3l0uJc2un2JavYcFlCe3NLNmOcxSxh2N78tXVOHcLy9kxs94C9bBZm5JdeMPoVAw7J3YMY0L2VO/bpSzBOPKYmJ90x0XNa22Chi2235HrqbvIP"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Positive occupancy at the opposite leaf
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a b d : ℕ}
proof_archive 1499 "nVTNattAEL7nKeZWmQoRu7SUlBxiiJNDfy6hl2CLlb3WbrLSit21HTfkVkpyLfScHlvoU/RR/CT9dmXJdgKBxr7MzM7/942c4NrwgqzMUr0ouaFrSwc0kKXljlZff9zQNYchSJHwb5+ZkpMPzF6SJd7ZI/yiAva+1qpD0awOp97rN9AMqbX+FtoC8qdQxZlZEytgrNTMvudsSt7/kLrwFRew92h1e0sW6ik0pRdUEKcZ3CwtOnQQMiySbtKl1d1PX+uQsiWssnRGk+AQBZtz6vuXCAlSOZ0S5vA5CuRIiopOUSfKljThYzkJbYUYwV+gaMiezJmi0WhEJkjosK5EZkHngg/fEb9iY0djXebmyOR+4uApkMz7VFrxGAnjMauOXCynaaUtiYtG2pRHSZYbeoWe9rGIOIwIr5Lnu15//9R+Ue8l9uV9h8Qc9RFQN/ORuaTULlUu/cKxjRRvbgvvfMate4z3A8zma3lCq2/f6STEPAu9kjMTgJvDIJusDYioIztPwciqSi0BVYqtrZdqpeMez2HrWZGoGvjOdjurNqiFgiGBAKOwCnR6SNfdG2r3G1YZcjXb9IjyKweu8yK1sswVd7r09BFVS5mBL9CSINqUx8hniTOsBOiJXRZFZz1DsCmGQTI2vox31dDFoAV0df9LgkTrPIOQZ3X/ewdUIZ193g0/dbieBGdGgtAeemKUAbn/J0DOnMSW6gue+4cafN/0kUPsHNH7LUg6cwwNYGyhYmFikWPacMiWV8z4LRV+hrT519e83mydNHbaMXUKediAdLyhH+v4dJuPH5YzZcrWDSrPNbANwyiQc4NxG549Dg/7eRBttqJPmoj6+rb8RA4fKzGBLsH08+bmjzFX3CiDbeXEK3ZWpGCcrY88ZpNJEIZ7/wA="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Erase the sibling coordinate only after
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {a b d : ℕ}
proof_archive 1537 "jVRNa9tAEL37V8ytEhhhC1pSUzW0hzSUtJRQQkIwYmWNsutKq1S7UmNCoIdS8gPac45Noffe81P8Szq7WslyQ2gPNvvx5s2b2TdKMQOlsQAPYQbrL999mEXgsQtUgH6AFVMI4SglWCOUSHIcIL2aVntCQvj4Ce0qt9uhdUPr95VgOeiqRmCQQGqoRwDr68+wpP/rNjGO4e5XmSjCLbQoJSDU4CkuMt0SVND4sLQSklLzo04GpxSvy8Qmzv9K/Y5JzLeydup5MIWGfsQahEFIOn4M7kJ7OiU+ezvSHMuKRDpEjB/h0pV/RQrMEiGCCdHc2tVOv3rqU1a436P8X11qw0x153mtDpBlYKIimFIEN+ETeAZcaPVCG6FUoA3pqjD9o+pg/fUboGR0lPZn9LbJitDVJzh1d1TTnE4WpWyfoKxod/cbhNRVCfv0VHxp+ZNVvCA3KNo/IhFLUhTaCwKrmh4QWhy40Ldux1mDsEcREs+YFs1G4WV41SsaRlLK/sQoLbCIlZBnOepSBsU58Hl/jxdsobdzvaRcRywX6RumPtgkaNKsb257ktgIRh2LLCO+ikoac1zf/BwNSXkeSHxEXhRJbNpNxLV9igY4eFuiYoV5BrEPe37XkpbD9M9C7STZXKSDOjjmS8rnP9DrB4Lp2h+40ghblLXUcOmGgUy5T6tXZZnSDjg5xpoKCpBuap29CuejwphKuo3svGRZyV4em0WMEMksMoOWziKapwlM6WQwitwc+TZH5Dr4fwQEGMT25sRMSCRPFVSdPKugynLIakl9jyF6DrvxBiQyh9mNLYx+o4FVj6kwNykTN/ARFG3Te9DJBjTtQbJ7R2upQyNu8BHYd1+RSR/hJStIcSFStA0NdMWkMtCTQK2Kwh8a9OAeW/fdmfYyt/mKDd/xFp8S5IpS5is4HbzIuG3u+GB8OO9H1CBPT+ajwe54PvoD"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Expand the shortened acceptance tests as
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {q k : ℕ}
open Live.High.Cache.Paired
namespace Rear
variable {a b d : ℕ}
proof_archive 1864 "nVTdbtMwFL7fU5zLZIuitRcwVZRpmgYdAjQE4maaIidxGjPHHrbbbiAuNhCCy13wBnsH7nmUPgnHjtuk6VYJVmm1e853/r7v2JRUKlqBZmLMaaINngMFHAbwjAnYCyEo8fxCpnia4umECMqBQAp5CIMtwD/CDQQOWcY9dCsmAjQMn64Y+miYUTYuDc3BJihhCjoMYehiAAQBKyCVpnzPNEs5RQfrNgVTUgEXJDv3wGncj/tAuaawiwXNv/0K3dcdfg0hvcJ4aganr4mJM6JNwgyNlpdPVMkz9ODUwIn1l6k2apIZJoUtH6P3sOaSFeadYoRjRpcv9Jg365i+81hF8QZVkikFMrm0QBwIVYIYujKvZkInGH/+/TbodmvjKFowQeHoY2wUERr2EwiWFxt/P7Fuf34vPDMpxupAjSFYJahmiF4aWBJVQ2Ezst9BmjZyIgrJc1gyLOiYGDalzkgvSWZAz5jJSksHHBdFrAq+tcFklsIcC5pvFuY/ynBRvBfe/MctdJQdwbpUwbTFagjnVwcYlwyGBGOmg6HdkHwwxLWwmGBNymsqrXv/IJkwiZ5UD2iiszX1uF0PnaJtq/+xQj5g+wHwiXJagGWV5m/d9JuHoM632D07lGNhYiNxzbpqg4doWGHBih4LFjmWvAs9O23X1DYKiagTxTKKCb0lDBt1YLiEfny4Nhe91US5mBVsZNBm6jCIPzXUaVZdgBT8Ck6b4FE94cQxGrWEGy2nk+DyH+I7dLbawYVr8LNv4gsEIzw9lzLHGzKB7VX4A9lJd3KY/7yDR560CsSi06Cc31zjZReeQFVfb/xV1NeveK083A/mJW5ofCTyuGAUt3dvD4W1NitEVzuPt0Wj/ntgbpqviD7XCOt1ge132VMW6VLO4D6Y5YaqignCDynnLUOhZNWCWOJHaEzsJ3K1ZQhI5DmMoroPm8gBkkxOhKldAadpJ2dnstl61rxQLPVOI1+M97m2/262/gI="
end Rear
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late
-- 2026-12-18, Kasimir. Both sibling masks range over the first
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1427 "fVTLbtNAFN3nK87SLsZSCkIoyCCIShqqAmq7Q8GaxNe16fiBPW1aVexQVFhRJP6g/8CeT/GXcMcZP9JSNsncO/ece+5jHFCIRRYQLJ8wQvX1l42Rh0Kkx4THAxVRVlBSh/jl6RxWF7XGEarvK1CqjYAtBs8vBkCxxAftc8zV7BkCWsQBtZylooQ5kx6nFfLpdZyWpLQD1eon/99wMmYEhFSwNAxkI4SH6uoaJf9eGS0OrIfDkUZ8tALKVVSitN2FKAJsMaDztTIjcUY44KyWKdl240TwwYR6sMzNI9ulQpSEbdvNsyUVWmRN0xRm2KbMdkjKnaaf3qUNT7W6bjNolNbk15n8OAzdJK8LBJcXZcs25y01phSvJ7Z2tBLsfuN1oxxxTqXDfXOq1Q8cONzudVZMZ4OAZ6+D9kV5UsIas+79+JyCVyI94VlEbL/J5nwSmCPotoOTTFPlquyt4HncmkHkDv83hbpMDVF9yPY/IGoDgrqDvBk5LdR73X4tOMIQOhJa4Ra4ukQUF+wM+rPuGG17c/sKEgEuTaFfYO3yaZJlAVuIbFz2CufbKOGjeDBH9e0GT5ql7DoopKz7x7LWQA9hJnn3D/XKNs7+A2mxThfoNO9ixkEiz+UFdyk9Ll4Wx13bNZ7COCVds1/fowglwtOUG6L39jle+HcJLJ/b9Oe33cvfpLqXTyFSLV+94Ye6CPOu/ewEu+4QVvuJ8Dm/3YQe3Qnd3gxVOlTyU5Lrp4+nGjFs8DvaMmP36TMPYeTxZCw58iT/dZvPoo4QJQ1uj9mkeyYkD2FYf9FCaYrem4H3dqeJnOhbszk6g7xveRq4k5IoOLKmmRhvM3tnx5nMGuqxps6LeEG6dCNd1kp5FzbkjI01ng3+Ag=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Propose the two-rank moment tables and
-- Uses Pair54.Split.proofTable from the credited S54W.Project.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 522 "XZDBSsNAEIbveYr/mIAUW3oohQq24qkoiDcR2c1O6mKyW7OTaO8efAGfwffqkzjZUtvksuzM/PPN/GOowLa2OS13SCvMsfS+zJB+YifBqtEkgZHv/usnw3yRALaAwQJj8Cs5KL53hMI6c82o0PVRGeiomhxVjx++pxJQ1Cm+9U3dLxlZisyGVr5x3Bs/GD49MGaJ0rqmFg+kzFK5t065tkF649s1R6hlqpC2wjsqxV0Anw1I29GG+AYBT8/Z4cu4TJx3ua+2DStdEjoWU+C1Fe9DnlxDdgy9m4VcOan8ezIZisYJeXGFO8UjTe9IdakMxfVTuiiyCGEBxq3bGCRi29cSdqiXXAXq5py4Y7nNFPvv37PcRHKzQW4ac2JX78RMbg0lfw=="
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Apply the symbolic scan before specializing
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem fetch (f g : ℕ → ℕ) {n : ℕ} (H : scan n (fun j => Nat.beq (f j) (g j)) = true)
    {t : ℕ} (ht : t < n) : f t = g t := by
  have E := scanned H ht
  exact Nat.eq_of_beq_eq_true E
theorem read_line {v : ReadBank} {e f d s : ℕ} (H : testLine v e f d s = true)
    {t : ℕ} (ht : t < edgeCount d) : allMixed (e,f) d s t = item v s t := by
  rw [← blade_bank]
  exact fetch (bladeBank (e,f) d s) (item v s) H ht
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Group the checked lines without unfolding
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1151 "xZPBTsJAEIbvPMV/hISDCioB8YBXvfgCzbYzbRdqa9qlgRASDx58AZ/Fu4/CkzjbqgWzFW9emu58k29n/22JQ9zqlAt0GSEIY+yeX3volvJ2z4pmKl30MJ52gN3LEwpcgSnim2yZGlC/KpqfRZUkd3rFJNJ+2BNrIT1TaMMPKO2iY2LOclkldu8hNvvbbbGxs1STbGVfoKtkZbgwdlQxWHyKE1GafMkyre/ip1+8dgSunrPGQS4++ObjylJnVTOZeQp/LXWdmjyTc8X2nLGRShCrNOIqriGUFIu6jfNSJV6gCrHY0vsbeKUCg1wO79k0oGqDg/itJGglZMlB2iNn2nQsbzqSN/0hb9rPO3LxwaEjdvUMG4d28fNDx9zVc9E4Fi5+2Xrv9Ou9x6pkzMRob35kGxPjZaH3+WTb2vXXWKZhllDz10xQPCZafqTJNYgDTdX0//HBRK0kbiW6lcxbycKSDw=="
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Both types of distance use the same
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1879 "zVXBbtNAEL33K97RbqKoQQiiioAAFQqiHEDqBUXWJl57ra7XkXdjEkU9UBAqnLhwR4h/6L2fki9hdu3UcdukOXBAVaWd2Z3nnffeTkIeIeejrOA5D+EV2Mc7zsJnTJ348ASFr7MhrSQYhggpXnz56WO/vwMkEST66MIIrqANT4+YPtHwoolCQH/9x0goi8KHKOupikvN6ZMs3HS4+twOIWc5Jen8SARRNskx59DlNU7LC2oszs8xykIO7rv4Ee7TDTGc2c9N2cgg5WmQMxXzTjqGuAbLk1iYdbhcWeSwhu5tC+1IDTLFMV+l9RTzilZarZB6SoiAd0jRyywLaR+CiD+m+E2iuIbodOn/HvFdWGlS2mCtIRbf/uABXc6V11IWxGK3Eq2PKJPUxHvLr1gqWXWRf8SHxdcfTr/A6oJDiLRdQ7WTKBhnGnkk21ci16sBYbDxWM5IAhXnT/MYr5TpmOwtMxaeR3R76EkauH0LA6s5NaSt6E+CmwBegF1cXvib6g1ItGW9YAXHgWVEyqNkSv3b7jUd6leucgH1fEwLb8VOQvu00cgYv6LlYHBTTkrkWwqKuaTVi0Sht7W4slMweZvAJYCwiJJSv7Bnz0xt6Epsqnu7DcoDSysYomhWvr3m1nVDWC8EqTtIjpDWFA1PKB5DTNtXT7le/ReWsG04bts8jPnzbKJMfesBmMHxGuOUpNxhnnJoNNxTpTbZh95RYpLi7pGQQv1TF7XCjT5anH2ixB6Nt7QMz6pQleFnCtPmqDlQYSdKuAzR61kG1jiO6tPWw13C6buy64Xr7FjXLX05nAUjpm2Xtevp14d2Li8c30tZsfj+u3wGlFydw4e05w1nyFIeM3/gzpRD3A2/cZ6MuJt+jn5HiqPCElB/pjkKmpjunUwHO38B"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Dispatch the two required orientations
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 2098 "rVRNb9tGEL37V7wjaROC5EPqfChBglgFgjYo0lwMwyBW5FBktCQdcqVIDXJpi6K9Fsg5ORRoCvSee36KfkneLinZlKWgBXKQuDu782bmvZlV43ElczxSJkpxZ4jVr2+x+u3PG99nouJHqpgexJLAZFLBm+NO4+fDm0JAOzQUxoh5QkefgAdAlmCKIQYwqRTcA0lZRQKvkqicSyWxxeoTQROpH4i/hvGRzAosMLy/103oaN0k6G+5LemGXNX1QwOjJj9GZSVMxBBvSTjRtexBTFrEZEciexAXjpeKJC3XZLQUeI+bVYfNH6rykuy47w6S8NjRsfr9b65shS5Zu0wOeM6wuY0Vpcz49UaGN3jdRL4mAW2aq1FW4OQNvNRuNFZ/vEffd5x6I1qavBtnW2iGF7bU77JCarfRvbnSlpzNxm/d05z+6mh8FBP1L9xiwanQJCzmhBV8cKvb1mwpmbrYA0dCsrmStFfMpm8cuGuzOTa95ZJoihuino1NaZTuanHzJnt6bPVO1VygZgt4OYpuHODbsoyflGN4L/jXoPCWbxVob3haDNyEdK7cbUlKewP+jq+I6hh8f5MG+AkjVVufqSOEojv7p4+os/wSZaGXOHeSBOk0yJLQVDO5gDIYtclcQRChwD1mcu/u/cb9nPlZvzRoiwpSCUa9AX/HF3sDMUohE6bUidMBvAZHKWkYXaxpPe2Q6qWrn3/hJl93xJrl3RS2h6dF3Esy0TFOTrYmssslIa7py3D50TeH1OqwBQJ4OJPtGbUJDnfGYhPp5feqntZ7ofdD7tD1jLX3nSh2gO2qWPMuCxUZRGUxqR5WE3g0HSL0N/WGl2WdmYyUerZVbQ+y9qv1MThvHOIzWs/sjkz7O0Rt013L6tVp+Qqf/vW20nKrTUlerpowbEnDF68qc/capPYtOMPq3QcKEVCI3mD17h8/yGc6/Emq0rZB9QrndlyDq7G05vpSZ4bfQhbG9nv7kNvbz1ScLXruAQ7lZbC1bV7Zpl8rSThjHPg8dMyhSrRLLLdsMLebJwVCe/AgdACuR59bqU6dZt5TZXpawjIJtQnrWRSxdsnDShUT6ZHENG+fty8MmmqpttNBmikc3NS182q/ieKzfYFZnRUTPP9PNHzVunek2Qx5kBkJa9HJOrn/w8tn"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Replay any checked collection of row
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54.Row.Live Finset High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 2164 "jVXNTttAEL7zFHO0IUqJFVUQCBIUEIdyag5IiEabeJ3dZmOn9uavgNRDVdEeK/VMVVUqfYLe+yh5ks7s+i8hpUmUeHZ2/uebsc8D6EaDoVTcB2cMDThiuitccPpIzz98dfFxznQsp9BoQjAKgUMAGhh0wIfmwQaA4hom4CiXJLTkMYyhD040HEaJ1By4WzoELiorq466Et2zOJY8QbYWPATvdW13GzbBmUANtsDbnICHzzo+6y48wxCUOkY5GwBXCYftDR/TOBwzqVhH8cU8JLzJM2mix5cyRGfErZGgIVyY3/0s3XjZjbd8U89u6q51OtIiiuU7XipY2b1xOb97T1WrgMOhCTt4fgCidtH6xy+kOf/0DcOhQ5BLBIVEzJk/w5pS6Z0iz7G7gSWLYj4Aptu+7EkN12kYt3Cdh3ELjkC6iLVPqoCfa7KoMg1HcCQfxeiIANlPBWlsOYIMKWTUzBVRXk5h7xpGbCEXwhNVs3lQqrHKaqxcA6nODBUFG3M4Wminc0pJFdUgHYLrSku5IYygyxIUwHAnUguIA3WT/sz1n9/Ap6yr4bRaW2Z4q1heFl6LnAiTGVZSBMgfhUGk/DRpplFk/vk78pOhkrotg6TMzK3O7x+OoI3fVrVWyShvfv+rLJTycwjIJBnhEJfbXoDBOXsEgLQfL3isZSBRU7Peqy6aouHNdwKOclE7Geo4svlFOK8iWwMCxCArgsFQMfs5UhZYuyvaEVVrtiHiRsD+3gHEE7gUV4b0eVf6PHexjMdiuzx2Fyy5szmIvjkYcxembZHpIxivMmiHvIdCV9Sei3KYF2vGeIILEaM8lSHsuPlsUMjbdJzSsTpmpXFJT97CKR8bWHOzGr10OaeKAB0W9rGXTKlzOV3q9JrGGtaag0juCjSBCTn50jmzeAcxdREJ6UG7VR2zMEmjcGwQbf7W4NZ+yUoiogmwrQ4W5wc8xzZBNOA95lozbjWZDXJwHWPZytBcfBnhVLEY3wd5nov3BQYSORhCFKoZXGbWKla3gudBFB6GyYTHVwVGWraddu+kzdy3nQ1XdPaJJZh15YSmXFWEwrHG4swyYO6l4412cQrDXnwY9whGphcCN6KY5jht0TsMVS303H/RlRa90daQS0Nr0Wvu/+JUHorimAgbtC1iu4s7BYtvOhzRn876TYviLw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Only four ordered jobs per power are
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
proof_archive 931 "pZG/ToNQFMb3PsU3QtKhdiooTYBOdtPRmIbCQW6LXAO31PpnMyauJs511Cdw91F4Eg/UNtAGF0kInN89nPN9HyoimdI1UvKC1UQmhPscJhxP+dEjNJvf7dwTsTeNCTl6GOjQnD06QE/vgC/NPeg3uH+0Rw3uL9FCRTIVd4QjhqaF6YqniESlEoQQEWHCIF3iopLXFeHkRmZIw/iy5L6XUVZ2LYWKSvrANx98f4FuPV+hWH/YXadYf+5BtzsqoWp4V0v5t/dBi3ejxbtR9R96N5re+23eo5BJ5OWEMX+g9c3i6U1H8fLOcVUfICBfBLQfUUJXGLcHhJPj4e4o5Nlt6dn1wqkXbr0YdQIK4cs4Jl+dymlWJufARemcJaN4fsUZi3O8ZK5v82UHPCRcJBCYwRpChBDWAPxPEmhczLaFDYozgqNvno0zd8NGel3DuYzlPzT02jW4NQ07sU5DQyyS+S4Bs77TqjYFv4I22wLrqLGgQv3GXLfzAw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Store five occupied positions as an
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
proof_archive 1729 "lVTBbtswDL3nK3jqbNQJ0iRo0aIZkGJNeliH3YvAkG05FhLbrawmDboCOwzDdh2wP9g/7L5PyZeMoqxYWbu1QxCboh7JR+rJLIokX8KY8wpOhvBWVAq8R8/Np+++77cSngLLy9tCjXBnBCcU54OngEEECTo0EhO1AEQKMZNSYGIFKuMF+gAWXIHUlXBbwRD6tAVd4IuKW+fAOA92nIfG2aM0sLN1bLb6xjkghOd5o86MqzdI7WrqGzNqzKQxJXRbdcIu9VixnI/Fku/0eInmJVNS3OGCQ/pEy7q5OOPxXDeY3hYgYPga3jHVifgNeNvRjXCDoimtzmXXmMQk6MPeXm0OGvOwMY8bs9cj1rR4L3j8LG+XcxWzAryjNvOJcaQZb33tyHgT9NJUceBsHzF4YDRyJW+5mdx2ZiMwLVFDRGw0k1pe/yTlUtp8+WiiAyxzSgU3n7/p934Cm68/cAx6rWEqAGeqVobDmkK9biHVUvIcyiJMNcV7y+QB7pdonjEVZ2jrmLl7rg9GShmunP68uMyvxYInsIS53zSLdfU86D7YfijBkxTdJC5brZ1ojXHROoxZhYPLdLrmLpkqCPj1EyqRX2NbizVc1YDgrCwXnVKG/CbUuAClF4o0xfUUmMJkRMkJtJ2ZSFYkNtTgCS63TFZCZfpyyXTxAf/+7oPAyIvfsViR8jFXmYaaRJ0Vss6B+f0PuPdy8IuhLwT2Ho+6PrrAHmwg0rDgM5zP1BXbTIrkGbG5MrvQK9L+KRwF7n3+i+as3ozK6mv2JNZqShRKlrXOMgZZDloOGUNdn2vQBe550RrKnM+Y/hrJFba7JUKKOLcRYx2hvxUFljoHr8rKFWZG8m2s4CQh9MRFj2t0YtDtCP4saifKOgV/RXUn+iNNJ2Xv8QTZ/wY="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Construct tentative guest prices by exact
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 1387 "fVTRbtowFH3nKw6aViUwMaCsVBUgUSJNe9vbHhBUgZjiEhLLdsg68biXfcA+YT/WL9m1HZK0pX3B5vie43N9703ENhAyzRW8GAFu8PT7r0/LVMrwEZ5bHDbGt6gjswRR2gBiprHPNKbmwIZ1JBMxX4eaof/lCl0KcocdxXQTXfRqtIM5+TCfLgjbpBJ34AnmN8HCqVeBs/f0HZc7LoEl2/F/We6cL5oFyDeENcfkRW9ZUoBO5MGJXNckTjI7I8NxPB7h9TAajfDg10Ksw5lLcgdvNt8tmmjTRS3EfL8i5diF29eY2a1N/9ARmdpaRDKdyQSHRkT1WKcR+yrTTMBTEFVNaCEaRXuUh+popvQt15TMxQUituYRgyfw9OcfBr5NED2wWDF0fbRf0XqGRvHjMfqUG+zusiD23yH2DdFG91zw4BRs3YeC+unAImNeIq/s36Zp/FYXBWV6tq61qlYFIRPNvHTB3d2BoQS2NtWzUTNzLJdLSL9628A4VtaiCPX2B+P3W23b/nzT13r/bPMLZVA3OzGuaslYyLb3qbuVy4VF92yWZolG/KrPiVRxHEu/zap4aaZFptW5KRkWM+LU8nNTYl+1rJiiXspNdUuE7iTk2bA8q87QaNU9FFs3DRxe8d/MIM2EJ+zOn+f0UygWidPixqFgNIozVRwqd0q7qqQGtgVVLGZr/T3NmYT3EyFWZVHtvBA2mUzgXV4Pui0vbA9bK5+q+hH9pYF8fKa3jDX5XX0K/Qblm0q2hzCCd6F+qWm91e90x/SRSJR4AZL71SPkJm78Bw=="
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Coalesce identical price pairs before
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 902 "jVLBbtNAEL3nK+Zoh8hKXJpGUdxD4ABSQQi4VTRyvbPxUmfX7K5JHMoNce6l4oP4k34JM2s3RKqEOFjemZ335s3OEyihrt9ZVSBEO2hhDg8/7mOYZxBFLSwWC0ins9k4hmd8z/HJ7HkIJ/HVdOBLNBY3xLGqn5IcqDmZQW22aB1E6VXHEUozuG4HAE5tajC6auGyB4268tHb3CeuVNJfoPQr/DJ6+HlHV6tNU30iYGH02sKETnYLl640W4iYfs4ShmdZkE89QGChBDIkL1ZWVgPBs1vzVTllNEQIEgQ48H/l048FvhaJbTQIQ1glqSTL4Axub6k0nOgRNFj0jdUwPT09mVJdhR42DX15TUQfvEhe5a58Q1HErL9/dT36Dt++95Cd41CxEqJOO2oS+RkLjwIw6MPKIc29qfPCL4254XSPb/+Nl4R2T/GUJrw0llaiNIsIs3apllPtIdX1uQkOCStftiBzZtwlE2jpEyN4vPC2OcrHPUF4k4x/idIOLdNFHK3Rv6TzmNy1S9Jhm6Tx0VPuGTTuhUblSMesjMmE6S73BNQwPNiupK5lkrI3uu3sw9KNlGg/5tcVPm79sPH3mItlrnk8QkUXyvnE5nrNlWKNL0yjPQ0SJ9xWkinIDOdhrP+oJbucHznuYLjBHw=="
elab "lateColumns " name:ident e:num f:num d:num : command =>
  Split.proofTable name.getId (offerTable e.getNat f.getNat d.getNat)
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
-- 2026-12-18, Kasimir. Proposal of the five nonzero score positions
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 1798 "hVTbbtNAEH3vV0xUIe3mRhKSJkRNJS4CgSKE3Ko8WEm1jteOG18i7yYNUR8R7zwgfoA/4U/6Jczu+hYC5cH27MycmdmZ42GOk/ItvL1iTshhPIEXaco+Azn4PHz5TumJyz1Yp8k6Efx9EsQSyBbGYHHmvmTxigK54XDjQQgMHHDRpGBAfJRMeGp0Kss7t51uYnCTE4CQS4g2Evba/FOZO5n6Uh246/NXyQYThpn66ljtJSkICGKwx5czE9copVFeFUoTYlcme/j6jQge8oX8mNzxFEggeQRbDCepvksdCPFtMatRW6qXi69KKBH4MXdVJCJgMoEu3N+DlnqF1C+kIYXaJEMDEFkgZIGQBUIaROa+VzkCL08olzyGfWsHPBQc9o0duqVcblLUtmXygUk9ssTzeGoxyYGsIIDbfDBjVQVGW5kKdDSHCW5cI+waOlO8fIqK12jUaQqPAC3F4baSKblTiQ45MAUL5ZJMeJgGQj7GhmQj1/jJGdlO+ToMFirZQNNDzTbSs+2OhwcTj3NtK/pj6JL5KmDEdgiNK4a1Ug+gpTwq6uus4TGcI0B3aGraYFW8FjwMlaOHV9hnFJ9cANnDxQV+RqM6iRrDekwphSdAevPRqEqfRSL0NXWYa7szq0EDeVDPFV2t6JeK3qyWwcseGaktuKzhZYg52msN1QnqFR6s1O1pyZYMLBM1k3bE1voqO32JHZyfn0P3eYfCUyAZFeaqvF6nP5oT1nAUR0ZzF99ng8GzM7MoIrbibzgXigscvIJ0Zu7k6K1XDP0bGaZZS3/9yOmiSDuZZJQlnWZ32MLdoudClKwUHs3g1n/gGtD5J9wVCnJqd5u9Zn+WKTWLXKFbtWZy+YkH/lKKzBqKill1MlSd1O03W3ba7uLTK9ZZKo7KegRtIdpSaFNymKdN8cfLWGh+Pr2ezT9XWdLLg35QDK7JRE5tbGSzNzv4T4siAlXEwfLf2gGya4nFLLEYV+ijSewruaSXHnA7ZbHPcZcVIVmRumInwxajpY+T+xx7tZyKn1v6QbmG8i1EVGuMiLOZ0qoCe2/Rk98="
elab "lateFees " name:ident k:num e:num f:num : command =>
  Split.proofTable name.getId (makeFees k.getNat e.getNat f.getNat)
theorem markers : tagScore 1 = 22 ∧ tagScore 2 = 9 ∧ tagScore 3 = 6 ∧
    tagScore 4 = 4 ∧ tagScore 5 = 3 := by decide
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
