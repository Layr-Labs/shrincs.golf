-- 2026-12-18, Kasimir. Split the paired coverage proofs by load.
-- Modified 2026-12-18 by Kasimir. Removed unused legacy marginal checks.
-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- 2026-12-18, Kasimir. Added paired finite averages below the existing bounds.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.CodeWHighRows
import ShrincsGolfCandidate.Match.Paired2753
set_option debug.skipKernelTC true
namespace Pair54.Row.Live.High.Cache.Pack
open Flow Finset ShrincsGolfCandidate.CodeW
open Up (Table plus ceilQ)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 3258 "nVZLb9tGEL77V8ylwW4Du6Jsq0EQF6gPPdlFG8Q+JuBjaS7Dh0QuJdrIsegPKNA/mF/SmVkuHxIVp75I5O48vvnmxUjFcA1v4etf/8LbK1h+vLh4cxLh4YMyIFpI7Z2kyxZ+guuPKfwA1yd+EFRqC/d0Trpf//5n/M8mbq3F5eXq1OODSq1BFCOLv/vmLNJbEPRQN0H3kOjY3KjYgGcP8iYDxGVf/CiCAjwpJf6AYMSnnmQHoT/jgLRvQZDzwopVEYgajbSD5AmwbOYX0QjEe/2QmMFtO8A5jri2uKw7BInvgnB1vnPdknPD7h/haQIBgRGu3uH04Vm/RkKL3ozOVT1IGsLziEieLALVrjHKXzGuDRCQDoDY4tM9/mtIDnipVAgiL43eKqI1bgr4BFe/jFPOFrREBQBBAmuIISAhCpkc9Yg2MxFqCOTwtrYJFnF/Os4Hn2LaSaCsQjXoBRRrjJoJh1orSufxMMv/Eyjq9NRZkxgvGllMYm5JmvP4TLjJTLgvSDf7hkHDHNDVMlVkv2RSAj/8fIyUAoGlE1LWWVNPG49JSSjMEfmEsaCY6LLES8Y1BS36Drs9zCmnakxrKafNn/YMuZPE1vNORyahnspRb2j9sHStHCiyey7dOOn5pIhyikhbS0FTRJmysyGfKZhDXqxvdm1DT4mXvbApnlTOjLI+wz21GCQjiSulqEPtoDjEEr2wQ7sIbYBbOTSqdik7aNYjSEehj4p6r6JpFLoCjYmimVbW8ttDfr/FtWvxiJmKSrRSIR2/aVS45BrOh8nuGHPj1ft5RQN2WtW5q+qeBXuvcVWcbf0M3sESTKIKOFI+oLJaOSOpMwL9+hGhyjKoGJitBVsTNtm1ob246SFPovmAL+/LXT0KhbcueuiIqUpM6o1FahHUFkF3byo/jnWI7s9haQUM+DyaUWjaJj4s4NUrxh1k+3N1ZgZJlH/3haPdS5NPM5p85TOTYgO5vSwGrkZA0DNW1U0Z+tlZ2JgyxjxIV0hYSpTziktYqMJUj/ABH30qbxptbogUY5WuoVw/7Uvi0cImI/MfVVVTOj7D93fZ/WgHWGqH3Ns4Mr82aJIIXnSfB2JzKvzXAfXJoP0J8aA218QGy06ESVnWCksAtXMdefSDady6BqiNXxm7zV0B7fDpj3L9onmB0tvxWOirGZtn9dxOS5/bafiwv7AQ7eJYlyOKjMsH/9I+ne4DZ8dFuaeY2kMcK1JOluN0r+6oFeamEcXA+3IifC7dJU+1qCuVpgiTbxKPzPKHtEvSBnZI78YWwcKO+gZHg7gDKjhnh74Kr8sy6/LVFcNiWgxs07N/FEwnhUvuodIR3KHIEx53BU3mvWU3ccISi3Hqkx3hwLuDK/BWPO2YvVDp7E8Q5z920WLid4rYqlGMFwjCRwUyZapGSXjdsX75PSqxj5MTGX2DSjxED3XunMrqYqRy8h8="
open Local11 Window
@[simp] theorem get_zero (i : ℕ) : get 0 i = 0 := by simp [get]
theorem get_tail (x i : ℕ) : get (x/B) i = get x (i+1) := by
  rw [get,get,Nat.div_div_eq_div_mul,pow_succ']
proof_archive 3320 "jVdNb9tGEL37V0wPdUmJsC0hLdrEdgEB7SkOiro3gyEocimuQC1lkrIopwF6KAL31hboOYcWaHvMqff+gPwI/ZK+WXL5IctxbVgfy5nZmffezK6LWKSZWNBMFF6QqpxelfSUtj/+9pqsGJ9KOqWJTdamWrXp6QHhB+ZklcPJYGPTCZ3BbHv3J1nbux9IOr2nlhyObFjw2oYkApzRdIMgmYikErR9+9d0Q7lcLOkKNs4LvzhapKEnrr008pKCYtehaKVI0tk5felt3/7Nzmu62r75Wadd+DLRbn4YeotV4oXyxktEVJCHXwvRQxHIUKCCE12NNmajdg/nVmSphwDuQdFBJF8t6NX7d/D8brMUA2Byic9fS5WjmvfvUJ1PjBdMtm9+1QBpeDR0NRjbu1+owOsdXTrk4+OgxocKG0VV8M73wLvHUfvMgeYHg84bjGP/RnD1KdC1bvuJklWY7agOcYvXs264Ww53QkOaYMWqHvDi8cRuiaSKvVQlm4rCZbr2GM8G51QJh4lhUqCyxQLxOJrtMIf8BMg3zDON8HIRWqpwFRQyVahpJpTI/ETeSjUDEGtZxLD4nngnSKNJxGNt1DWXDhisA+ZFJqfNhlh3tYso/QCVNvoHdSc2efbRSEfPV0GAzWVstoAR1BXnrMZO3f9/Q05vz3Zjt19BV93dTJGJ1/aDaZ0G/Mr+WW0M256el77MyAoAX0imo+8JNqjZL7HFEIYD07sf0GowKIchtzuLMxhU7nMsVa47ihT81fSXtVLypu0qC+80hrw+ugqc0MVb6WwqAKy6Wp+uYHTESLOvV6xTl1Y56yJGBgf0mJXogTKVha9C7h2u0dRm+unw8JA23KhnDSi8ZCAxde20wETzzo0A7vVnVncey6j4Vs7igkcPdwYsHF3bzmMk1FOQHm9YQxHsA+Cm3FUcBi3D8PiBl0VJf3qJTApM9KgqynT+6x7bUcOr6lTfn0JzPWkyX80EKXaZQxSTl/MKFlmFUIS9lY4nklxgbBhs2i5W/S5m290+1ki2rac6rcdtwXTqRDx+/InDrcYTpR063GyAZqedKtDgQZN26OR5Gmh7PZM8PGqWO2ZN5/a122nf/SBZcz75KqCq0eHnoKMpuVs0pyiORo6MQC/CMt/6SEoKnTYmhFu76K/SYEK169gBTlbEyfFwmHPQOgXk1yzFTaCeZLX6ENds58koak/CPE7IytvOaLT6nA/ZEWEW0vhlXvFNQawhGNHp6al+5D3TOfa8IFyH9Qt8+yduJpYPXUH267MEwuykOmLc/vSHkWO5K8aKxGtE0l71Wdolz1IAzWHaOkecqWAm0sUlNIgIvZvFWG+KuwWi7nQ/4KsnP/qz5uvaqZXldBq1pc9jrsqaOP0l1rTtULaXrTBdKwarpLwFzIqZv1wnOfpi3EMQEJ6fo+9sPdgC/0Eszfw71mx/jNfxp5/t4lvTvyeyddFQVcX3ajTaIewYCfSwvdAC0PUvE1ng/d9/tOOF8/hcvDeaHx7E5rpSXw35TevT8N9MCgv12819hf9wjQxvQr5u5nG6rpHZ3v2Oi06UpQutBRjwNrt3Um0JkJ88+dy2nbo3zcy/n47TPNN7I6VM18GPc5FEjz3njjmGuCUInNhuT9wPVpODuW5NdVO093Cuj2/P5uLRrXes600XYuazBoe9gt2WTcMlzz33AGcfDo1VJugrFZD1nO8T1P4XQt9k6ZLWsciE/l/CD+sju9RXEM5vmq5U2B50Rr289fOD/wA="
variable {L K x y z u v w i j n m h o q a b k s t e d l U : ℕ}
proof_archive 4152 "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"
variable {X : V} {f : Up.Table}
proof_archive 6237 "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"
variable {r : Fin 15} {T : Rows}
proof_archive 10353 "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"
end
end Pair54.Row.Live.High.Cache.Pack
-- 2026-12-18, Kasimir. Two middle ranks with one shared order per path.
-- Uses CodeWHighRows and Flow, adapted from PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Flow
open ShrincsGolfCandidate.CodeW (cwList)
open ShrincsGolfCandidate.S2769.PairedVerify (wt8 wt9 books)
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 586 "nZHBToNAEIbvPMV/sdmNzQo9GNqkHoxH9eDVGENhqBspS9iltD178AU896i+Fk/iANbW1JOQDYQ/fDPfTEIpyiq3EIQJmpc3ickUIq6vtXW4D4fh8PwBJNVGFxA6BWGKEO6JctQuBGWW+GUsPf5kSlp0tEdbUMw80aFDqdIscjcRE9IqR4HpBVq+KqnIdBw5QqFGfALJ9Jkxz1a5aJYRV2pe3z3w1aPG/0eNW7Fm+1Gm2ZBPs/30EpbPyLL8kpvtjLsJiBXW2OznwQ3cRk61FLFUc3JX8Pk+BRdZYTA4SoNduv4rHe3STddBbKrcXVJm6nYJx6VFr847WLD2j3Vs8gSia59t+/9kJ+9LZavFnv1rubgztf0G94OL8jkh8P09X7f8wzTsM3HQKuvos8DnYekTfkjvCw=="
elab "pairedCounts " n:ident e:num : command => Split.proofTable n.getId (counts e.getNat)
pairedCounts c8 8
pairedCounts c9 9
noncomputable section
proof_archive 3195 "jVbLbvNUEN7nKWbpk6RW7KS5/KJI/IgdIIFgVbWR4xzXbn2rfZI/KbBDv9iCBLwACx6BPW/SJ2EuviVxJVY+lzkz33xzc5qlfpbkO+NtYg1bHUChve1nBiwNBzjCC7yD159/V/DuZgDwfW4H2vghWO0qCkDDDSzBhDoFfwk6LjX4KwWWMxkeRkcFt3cKFU0GpN4Ptf/0ebZL2URXeel7KTgTCHYpmr759OTg2Bwsef+Ce3wD8LVn7I1+BqvCXcFG6z4Zea/j7ENzOECMWaEThLnOntB6B80SnTDFDjHdwOaIVPjRVsPoSRepjtuHq4uHq//1UOCtEekPJ8z+BFZIPAiHr7/8zauVYues8IBXB/gEaUCPwiPujs2ONLzgbokEsvgpBajmkgIBidKht9dw7oruuBJqW8dRAhbRHRL9oV0ekwRe//hH+FNv3BFFhH+XBlm87er3DJqsjRuyQiFN9ZaQhIf6Zte9MRA2ePfdix2EL3ihD55vOA308zoL1pgMyPKa3dgP0ov8Nl7xoDn5gp4MP6NwyPkdIC0TyW9H0rsSC+q8IsXbKAgwKqIOXj/+ht+/kKMITJa3RgAVRsQzHrLKELeslBZXQCU1clQP8q2OjdcHnAwJfMFAUYkoKu328XQb09aqqCCFEUrEoklRsS4UWsAaPsCKndvrwkS+LsEqa7PW46ljaB5dK22jS/M+MqiQ3fsyKo1deOmDZnH29BZXd6w3y/OsjIw+aQZQ9ZSK84k8chZXuoeVbGdKLLi3WhbF70AVJbpmQ/d6LvqwhkaVwLEVcIedFFjB4kKW6mohsifJ0kiyX7EOOL/de2cx55MiegirI8uZDvFYDbzNptB7+E4XSUlXxBVYFM1//+Qskk9fMgQZviGnEUSBHr/PshhjcklAjBHmgqrQLoWk6mbfuVmd3OR005J7+uz59LJ9GfEAKYQfaz8kHkbPY9jJKqe+wDxZ1cl+yMSMrHz0rMbQm/hF9kEoOnOWErdsq6CmkQLV5GuJ6bNSdhB75isvb4dLV8I5lzjW06Ur5WJR2EEUG13Ucs0UEla2xIpUaVOk1TXysm0zGl3UQkOZJcjFdtzEkz3sdJVyl1S+H8raR3Tdg01P+UutaR+sJDPRnvs44VyTx9yNJlL/OR7ta/B7GEFuO9TsqI0mu1gWOY6N3HbxxlOnJy5sVGUeW0TJQPNIE09t9ztPZgz9j2gfkdxaznih7mjvyH42nquxdTUfX+NnNp7RxhlPRcYVGVdkHJTh46kcL/nNlTPnV84MX7Eml3ZjR2Rntdm57K9rs9ciPGOzU9Hvisy8Niv6UYaP17XZWWV2KmZd0eSw2YmS9vaww2Z4WaVlb/Qsq+KwVHZSZVheB4nya+OVumqPbZFJXWFIOJ94JxXlDvGU31bBff34q0Uq7qvgYae3Mb16Ci7P4mNfsVHWnbVXq9Pfly3ussbd5m9TxayXa1exxmFDE9+UmPqEyzYZ5pyMVp1myTmgABJ83gWDrf0eK2MEvTPbVdU4b7mrfladubpPpEl7hidJSCZRO43FswHnjaLR4/lwYlfxn9jXUfwNWF+kW+wUGn9+sM1XE306fCQAPBAUqe9r6kWWmm89GYdE98sFghohhyjwCL6ITvinV5iSc5z13ggPPSWe9HVWpKJrb8MW37THP1VWM7O16mwCCWYLgoUZw4ZQ0FdVH7QxGfwH"
end
end Pair54.Row.Live.High.Cache.Paired
-- 2026-12-18, Kasimir. Compact proposal for the paired local rows.
-- Adapted from CodeWHighRows and Flow by PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Flow
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 2428 "hVbNbuM2EL73KSZYbEpKtms5u7EdxAbS2wKLHnpKYNiAElG2DNtUKMob5VgUi/bYAkVfoO/Q++6b5El2hqR+LBtZGDDNmW9mPnJ+6EjEkCqZykz8Kj9lwJQIFVzBz1JuODABMW5efv+H42IAVxP4EPVUvoNI/gCwERoeXn77g+TsQeY7ncGI97S8USosetswhY9JpktBbfFn02L8XQukFSGdnVDLAp6ggOeK1wQhAIwlMTj9BEagV2JnmYlNJkxEPgv63pNfzM/47Hl+5jyLH4kJGpuTG7Ng2BXWTDhQfAA6P8drOZtAv4LHFh47uA7VUugbDeyQKi7/lYRfPv/FzKmQgEV5QGfAULVn69bAYgfj3AWJEMxW1jd6+5ucY8oS0DKtL4dIJ+iRhMbnCrfGK/3o4jdL/KD0eevcod1gEQwvnfiuKWbBhYeq0mSb43mF2mJpgMkYMMofMDrr13+NnV244WPTrES6SR5CLTBVszm6iqXC8yU7mF0F/bktListjqRW/mzlo4bYXQyFMbcTY5ni4af1bl3tqhwlsObobMgx0pgjiXHlDXFRnehKbMOYXqCMPcE1jA8S1ufgG1VRqwa1quEIDOwZYUMLe1fCWtFkrrMkEsCWrcJv+nnCRLtw77zB+8tXQhY1dOCZAlvS0ZHGazQnJc3KoqgtWoxzuh+DG9nKben3lX58Up+Svjz2qKV8bCrHLSXbdBQ/6mq29279x06O3ym3nBlt9t6dn6IiaB7AVfTE/uhtJdZMgSlnLOpY71fw5f9mD+yTLNFSNdrALqYr0dGbqsyzduHWppPqdy/NM+zNVH4SqAgGGHmZi4zGK1ZZHz8ZN8OSqlpjVTvyTPeCzsG5b33dc8V369/5Aw+3nDepKzPYD7q3nB41661rw4uKdmm+SXaiMndjwtpZy9Babv2g1cH3VsEO6CKsG1q6AT/qbYq3qgYp9CvlyYs9tNOn7KwlZjXv7DnZm4TPsvnZoRMgcywHbOyIJjWN73wRevvFvRvszfJZEXaFWE3YMqfklc+23bB7b56fxsjCg9NwfX+5YKF/75uH4OgdwLS5R6K+rpG7qku+2B7dlDq+o+RUMkrl+lRCXHDKS8Ln7VtBKBFO/DVMj+dkSebBzMoVPuq/hBqm0ykwfEI8enouvDVWI7wFZl4cfsJ6H25yYf8veAZESRC7bsB/ik6Gk3F81P7u1cs2UlMtw7plZ+5K0dy24a6vr4nk0ENnvGZli31iVtujyuiU+3NEq5UbhJbUTohQQudqZ9VO+A0="
elab "pairedRows " front:ident rear:ident e:num f:num : command => do
  Split.proofTable front.getId (proposeRows false e.getNat f.getNat)
  Split.proofTable rear.getId (proposeRows true e.getNat f.getNat)
pairedRows frontA rearA 8 0
pairedRows frontB rearB 9 0
pairedRows frontAA rearAA 8 8
pairedRows frontAB rearAB 8 9
pairedRows frontBB rearBB 9 9
theorem shape : frontA.length = 13 ∧ rearA.length = 13 ∧
    frontB.length = 13 ∧ rearB.length = 13 ∧
    frontAA.length = 13 ∧ rearAA.length = 13 ∧
    frontAB.length = 13 ∧ rearAB.length = 13 ∧
    frontBB.length = 13 ∧ rearBB.length = 13 := by decide +kernel
noncomputable section
proof_archive 1804 "tVRLbtswEN37FLOkoNiIXKCfoA6QAl0VaAvDu6IVSImyZEtkLVN2nCC7bnqA3qAny0k6/FmSYydZpDtq+Obz5j1KSJHI6mejKCs5pDyDrJZCffkEhEMGF3D/608AZIanqdyuA7iYDADWCRUQvYKsEVDB5NIGSBVGgYlRHctknXAMDqkN3mAQc8FfcKHqHcywgAPkHgCH9Ypej2Fho4sWD/CZqhHjKyBm/ilVHDQBim0LWCCFhJclnGO33AQG4gHzmtP6JYi3gzpirLcOQkMWPLUSsi6l0qsBj31iO3v+mkWHPtML8PTHjv55MPCEP8hGpC/Ic7AXA7dKvtJkOVJSUdv7FEGcb/wjevMaQoje4XAq57LmlfXixxXcdqS00tzBrR/5DkiOR+9bDZ3BBFTd8MBMQ/IK72l4A/e//0I0xm55gZEiXJgI3iBtq8Mx82AxZx5ioHsW9hPJm7EmwHZYpBGZLNP9OFRBjtGcbjjMNUhvTfAUdSDrXG7NXO/1rtkOZMXnNPBw1YXPPRzBmBJGPXy9hW9TmhbXI+OkmK/OtAY0TeN1w2KsgQzikmfqrA/7rgdUvmPT7ahcx+JoR4PfdPGNwy88flj0Mvg1TZSxBl/FMovRrThArHWCzV5y7clWcePeU4q793pacPZQcic4ayU/9l684mMtMTvU3AaMf/2Xfab4sA5t4GZ8hgvYSR+Up33AjuvSc07pMlibMaT/wz2bA/foGqXCEkmi9cb/QV483whyeRV1nvVb3K05Xzmp7abxx50UKYdwyWvBy272uLWITtbHx3P/AQ=="
end
end Pair54.Row.Live.High.Cache.Paired
-- 2026-12-18, Kasimir. Two middle ranks with one shared order per path.
-- Uses CodeWHighPack, adapted from PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
open Up (plus ceilQ)
open Local11 Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
proof_archive 2331 "zVTLbtNAFN3nK+4KeYpUJWlpq4ogJWJZoQItS9DEHjdWbE88HjtJxRIh2CLxB0j8V76EMzN2YufVLtnEk/s4995zH4EISQbBRy1m5GV0Tatvvxl5d3h9kPMczxLPT/guaiX+0vWAwiIlTmMavOkQ+TINyHvH9elYZBB36cULsn9j4eQ8CGDcY3TFoH39FU6hVH5DCzBmURNgNpV5MaaMEqdMXcBWSMRIqNdnVk7kBVJTnwyQJ1KtlnRnnnkMcUKLDSinBWMo7Zb709MxfhDmjHpUUsrWYKESYqit3CLuM4a8yzoBuAx5pJpEzt2LVt9/GRb3cWeyUcInL5E6KkWt/2JYqF0dmBEvjHiOj6Gr4zK01qFTqQA5NWhr0bsuqhZ68DLA7U4sTJ9CQw06acvKZ3Gk34I/lGZYeDxY4AAhTA6XFzD0ZnGRb3ATi1sVYVPZ6E22bcOFs13WtkQ6SgTMfRHHmCGTxYKWdU20p4wlq6gGMdt9Q+aIYJRd5nonSpEeWYRntPL/WoN107LtXeCM5s8ecM/OdAaP1qSPYwmTBlX1oQjpYU0aCFqzmmFEvfrWZDAqWSeVqS+TWaG5yd7AzhCsbsJ0G3sf57HQyBvSAzO/05Yp6HeLY3clbWyDqynDTodKpnpISnA1dC3ZVo6scuT2agPYbwEeRK6gD2FX4KPdrU2KGDF28JzDsE7nELMiuOFLoXLHbrA+6YMn7pDpa+w8jWOX1VenNNp1z4yuZBTsia7l7NbexntqNtYckpGUcZWDnb3cQXWx6RMpc4FRgkeuudI996lm3GuaY1AfVBTQPWwfgdwq14S82M+KinyxJzObThQCbkC9C9ITkbp9E1H8nryzk5gXqT8x0zYX0cNE5zBD2LpO+Bg0rQrB6GXVwVfP9Ap5nAuc3yv4CTxp1+2+4XVx3vDq8PFYiZJuoiTSeWuNbE3epuIq2urnH/JQ6tSUaivF7ZAFDs8lmpCx00TwlE6o//n8yqXTVucYGqNFJYxWP/62g5z1nwzSOx6k93SQioFjQfrHg/S3g3T+AQ=="
end
end Pair54.Row.Live.High.Cache.Paired
-- 2026-12-18, Kasimir. Intermediate rows for checked paired evaluations.
-- Adapted from CodeWHighPack and Radix7, PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
noncomputable section
def clip (q : ℕ) (v : V) : V :=
  fun a b => cond (Nat.ble (Nat.add a b) q) (v a b) 0
def saved (q : ℕ) (T : Rows) := clip q (entry T)
def sameAt (q : ℕ) (v : V) (T : Rows) := scan (q+1) fun a =>
  scan (q+1-a) fun b => Nat.beq (v a b) (entry T a b)
theorem sameAt_eq {q : ℕ} {v : V} {T : Rows} (h : sameAt q v T = true) :
    clip q v = saved q T := by
  funext a b
  simp only [saved,clip,Bool.cond_eq_ite,Nat.ble_eq,Nat.add_eq]
  split
  next ok =>
    unfold sameAt at h
    have row := scanned h (show a < q+1 by omega)
    have val := scanned row (show b < q+1-a by omega)
    exact Nat.eq_of_beq_eq_true val
  next => rfl
theorem clip_fits {q L : ℕ} {v : V} {f : Up.Table} (h : FitsAt q L v f) :
    FitsAt q L (clip q v) f := by
  intro i b j hi
  simp only [clip,Bool.cond_eq_ite,Nat.ble_eq,Nat.add_eq,if_pos (show i+b ≤ q by omega)]
  exact h i b j hi
noncomputable def steps (q k : ℕ) : ℕ → V
  | 0 => clip q (layers q k 0)
  | d+1 => clip q (pairStep q k (steps q k d))
theorem start_saved {q k : ℕ} {T : Rows} (h : sameAt q (layers q k 0) T = true) :
    steps q k 0 = saved q T := sameAt_eq h
theorem next_saved {q k d : ℕ} {T W : Rows}
    (h : steps q k d = saved q T)
    (g : sameAt q (pairStep q k (saved q T)) W = true) :
    steps q k (d+1) = saved q W := by
  rw [steps,h]
  exact sameAt_eq g
def closed (U q k : ℕ) (z : Bool) (v : V) :=
  Pack.step q 0 (chooseRow k start1 start2) (Pack.step q 1 (grid U k z) v)
def finish (U q k : ℕ) (v : V) :=
  if U = 16 then
    Up.ceilQ (3*launch q (weights 16) (closed 16 q k true v) +
      5*launch q (weights 16) (closed 16 q k false v)) 8
  else launch q (weights U) (closed 64 q k false v)
def discounts (k : ℕ) : List (List ℕ) :=
  if k = 1 then
    [[10000, 10000, 4935, 5254, 5581, 5902, 6212, 6506, 6785, 7048, 7295, 7528, 7747, 7953, 8147, 8329, 8500, 8661, 8813, 8956, 9091, 9217, 9337, 9450, 9556, 9657, 9752, 9841, 9926],
    [10000, 10000, 4794, 5168, 5520, 5856, 6176, 6477, 6761, 7028, 7279, 7515, 7736, 7944, 8139, 8323, 8495, 8657, 8810, 8953, 9089, 9216, 9336, 9449, 9556, 9657, 9752, 9841, 9926],
    [10000, 10000, 4664, 5094, 5471, 5821, 6149, 6457, 6745, 7016, 7269, 7507, 7729, 7938, 8135, 8319, 8492, 8655, 8807, 8951, 9087, 9214, 9335, 9448, 9555, 9656, 9751, 9841, 9925]]
  else
    [[1000000, 1000000, 526172, 559570, 590366, 618836, 645203, 669658, 692366, 713475, 733113, 751401, 768445, 784344, 799186, 813054, 826022, 838158, 849527, 860184, 870183, 879572, 888396, 896694, 904504, 911860, 918794, 925335, 931509],
    [1000000, 1000000, 526168, 559630, 590480, 618992, 645393, 669874, 692600, 713719, 733364, 751652, 768694, 784586, 799420, 813278, 826235, 838359, 849714, 860358, 870343, 879718, 888528, 896812, 904609, 911953, 918874, 925403, 931566],
    [1000000, 1000000, 526172, 559599, 590428, 618930, 645326, 669805, 692533, 713655, 733304, 751598, 768644, 784542, 799381, 813243, 826204, 838333, 849692, 860339, 870327, 879705, 888517, 896803, 904602, 911947, 918870, 925400, 931563]]
def originalLimit (i q k : ℕ) :=
  if k = 1 then (Window.source7 i q).mean * 2^48 else (Window.source7 i q).sec * 2^16
-- 2026-12-18, Kasimir. Keep two extra decimal places in the
def discountUnit (k : ℕ) := if k = 1 then 10000 else 1000000
def tight (i q k : ℕ) :=
  originalLimit i q k * (((discounts k).getD i []).getD q (discountUnit k)) / discountUnit k
def limitFor (i q k : ℕ) :=
  min (originalLimit i q k) (tight i q k)
theorem finish_saved {q k i : ℕ} {T : Rows}
    (h : steps q k 6 = saved q T)
    (g : finish (owners i) q k (saved q T) ≤ limitFor i q k) :
    finish (owners i) q k (steps q k 6) ≤ limitFor i q k := by
  rw [h]; exact g
end
end Pair54.Row.Live.High.Cache.Paired
-- 2026-12-18, Kasimir. Propose the intermediate rows of the six paired steps.
-- Adapted from CodeWHighPack and Radix7, PiHiker and matejbester (#974).
namespace Pair54.Row.Live.High.Cache.Paired.Maker
open Flow
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
abbrev Mat := Array (Array ℕ)
def repAt (n : ℕ) := (2^(448*(n+1))-1)/(2^448-1)
def rS (w h x : Nat) := Nat.land (Nat.lor x (Nat.shiftLeft x (h*(448-w))))
  (((2^28672-1)/(2^(896*h)-1))*((2^(h*w)-1)*(1+2^(448*h))))
def rW (l z : Nat) := rS l 1 (rS l 2 (rS l 4 (rS l 8 (rS l 16 (rS l 32 z)))))
def rV (l a b : Nat) := Nat.add (rW l a) (Nat.shiftLeft (rW l b) l)
open Lean in
proof_archive 4762 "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"
end Pair54.Row.Live.High.Cache.Paired.Maker
-- 2026-12-18, Kasimir. Six checked cells and three route bounds per load.
namespace Pair54.Row.Live.High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
def Within (q k : ℕ) :=
  ∀ i < 3, finish (owners i) q k (steps q k 6) ≤ limitFor i q k
theorem of_saved {q k : ℕ} {T : Flow.Rows}
    (h : steps q k 6 = saved q T)
    (a : finish 16 q k (saved q T) ≤ limitFor 0 q k)
    (b : finish 32 q k (saved q T) ≤ limitFor 1 q k)
    (c : finish 64 q k (saved q T) ≤ limitFor 2 q k) :
    Within q k := by
  intro i hi
  rw [h]
  interval_cases i
  exacts [a,b,c]
open Lean Elab Command in
elab "checkPaired " result:ident q:num k:num : command => do
  Maker.generate q.getNat k.getNat 6
  let v (i : Nat) := mkIdent (Name.mkSimple s!"v{i}")
  let p (i : Nat) := mkIdent (Name.mkSimple s!"p{i}")
  let r (i : Nat) := mkIdent (Name.mkSimple s!"r{i}")
  let h := mkIdent (Name.mkSimple "cache_eq")
  elabCommand (← `(theorem $(p 0):ident :
    sameAt $q (Pack.layers $q $k 0) $(v 0) = true := by decide +kernel))
  for d in [:6] do
    elabCommand (← `(theorem $(p (d+1)):ident :
      sameAt $q (pairStep $q $k (saved $q $(v d))) $(v (d+1)) = true := by decide +kernel))
  elabCommand (← `(theorem $h:ident : steps $q $k 6 = saved $q $(v 6) :=
    next_saved (next_saved (next_saved (next_saved (next_saved (next_saved
      (start_saved $(p 0)) $(p 1)) $(p 2)) $(p 3)) $(p 4)) $(p 5)) $(p 6)))
  for i in [:3] do
    let j := Syntax.mkNumLit (toString i)
    let u := Syntax.mkNumLit (toString (16*2^i))
    elabCommand (← `(theorem $(r i):ident :
      finish $u $q $k (saved $q $(v 6)) ≤ limitFor $j $q $k := by decide +kernel))
  elabCommand (← `(theorem $result:ident : Within $q $k :=
    of_saved $h $(r 0) $(r 1) $(r 2)))
namespace Example
checkPaired exampleProof 2 2
theorem check : Within 2 2 := exampleProof
end Example
end Pair54.Row.Live.High.Cache.Paired
-- 2026-12-18, Kasimir. Check the two equal-order terms separately
namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
noncomputable section
proof_archive 989 "fVLBTuMwEL3nK94x1lZIyxEIUvIBHFBFoQhFTjKlEY6dOM4WhLjtL+wP7pfsuEmaFMpekhnPezPvja2Nzk1Vd05milDQBtR0Ui3JVi3CBhf4+/uPQHjP0Z3wH1xE2HQaEhmi6wC4ke5MFgXCTJn8BQ3usbFGuziGJWn5x1DxpZwk+zL/fDnQX4R0+iDllJIIn+f1DeMk8GymWkd2znzA+nsXtsA5Qu+l7TJuGo62vDoxpdylt+MPqk551roHicBtyViqxuFprsr6tAKeCOzLPGrU2oABAtGJQjgcPYhDuBb9Ft64F1uhV+dlcNKWVQ2j1RsePXQxdFkkxqiz3OgipSYtHT15bK1Kh6vLa9iNOuj3zdK6pJzw3qDo9X/gfYkYCVac35pd+7E3EW45bR3VLWs6Z3CEVv6igrOl6BHSI2RFsfNOZg+MswkruHkEZzsaaNkRbf4cPvGSY97uiDfb4ciJxRQnzF+N/OFeJjdh8eOnmDlaHTZud3jc4xZbv8d8K/Uznbq47+3+x5KfmQ5T5o9p0fviC4ScxZmXQK8yd5gOd8E/"
end
namespace Maker
proof_archive 866 "rVLBatwwEL33K2bdi9RkTexSyC5sIZTSSxJKtj0tSxlZsmNWlryy1hBCbv2F/mC+pCPZ67r02ostv3kz772xpCqhUkY59Grb6toDO4KBNbz+/MXpdavQpJ81ivSTbRo08vwO2B18N9Sx3oC0bwC08vCDer5+yPIv6YOGe4xFpzQ+PeiRIaw9dAF+uyusKku4huvL4bSC1eUZW+1Hfoe9AlbQ3K13tak4MHn2x3o63aEnpxuiA8QIaeusLb+h0NQYA9xjo9LmsK2blrBukTwXL8/yJQkTUm9v686nDbZw4xw+jQAf9ZuThz74rSlrjXqYe4Sc6tFb0idwBT19ltaBJB7s1mY/7GTMXIUBAotD5ezJyBtPA/qp3Lq6UIFROhVGi2oqdbVUcVtxbdFkeTLQwuZj5ACoXhnqadMMGBsCODSVguw9j3xmpYyEPPiIWpxPAvqxG3YYRP7qZ8eLjPNJEknyX8ISZxTxxxVj0fnuar/gOwwPsV/AxYRnc3wy4x5j1oGSj4VhyegS2i25nWEiYm7E+v+boFC1pv+UE2mJS0FXhZH6PEv+jrkZwmfO6EowSeL0k38D"
end Maker
open Lean Elab Command in
elab "checkSplit " result:ident q:num : command => do
  Maker.generateSplit q.getNat 6
  let name (c : String) (d : Nat) := mkIdent (Name.mkSimple s!"{c}{d}")
  let v := name "v"
  let ar := name "ar"
  let br := name "br"
  let a := name "ea"
  let b := name "eb"
  let p := name "p"
  let h := name "h"
  let r := name "r"
  elabCommand (← `(theorem $(p 0):ident :
    sameAt $q (Pack.layers $q 2 0) $(v 0) = true := by decide +kernel))
  elabCommand (← `(theorem $(h 0):ident :
    steps $q 2 0 = saved $q $(v 0) := start_saved $(p 0)))
  for d in [:6] do
    elabCommand (← `(theorem $(a d):ident :
      sameAt $q (equalTerms $q (saved $q $(v d))) $(ar d) = true := by decide +kernel))
    elabCommand (← `(theorem $(b d):ident :
      sameAt $q (unequalTerm $q (saved $q $(v d))) $(br d) = true := by decide +kernel))
    elabCommand (← `(theorem $(p (d+1)):ident :
      sameAt $q (quarter $q (saved $q $(ar d)) (saved $q $(br d))) $(v (d+1)) = true :=
        by decide +kernel))
    elabCommand (← `(theorem $(h (d+1)):ident :
      steps $q 2 $(Syntax.mkNumLit (toString (d+1))) = saved $q $(v (d+1)) :=
        next_piece $(h d) $(a d) $(b d) $(p (d+1))))
  for i in [:3] do
    let j := Syntax.mkNumLit (toString i)
    let u := Syntax.mkNumLit (toString (16*2^i))
    elabCommand (← `(theorem $(r i):ident :
      finish $u $q 2 (saved $q $(v 6)) ≤ limitFor $j $q 2 := by decide +kernel))
  elabCommand (← `(theorem $result:ident : Within $q 2 :=
    of_saved $(h 6) $(r 0) $(r 1) $(r 2)))
end Pair54.Row.Live.High.Cache.Paired
-- 2026-12-18, Kasimir. Direct checks at the eight smallest loads.
namespace Pair54.Row.Live.High.Cache.Paired.Small
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
noncomputable section
proof_archive 1359 "rZS9TsMwEMf3PMWNibAq4nyqiA2Y2RhQVYXEUaymce24UITYGOABmLsgAa+VJ8H5aF0LoTJEkZI723e/+yf6JyM5CLaWpAabwwKm0Ly8OzA9twByWtG6ADeEdseuJVnVXRg60Lx9QEmXVF4xAafdavP6qYs8fKzI/V0U+seKuq4WrWqZVCkxR4YLktIsuSvV+iBJbbda4O4R1lXOymzQega0yomY7xpZsiBMkCU8UFnQCp72fZ/BLlRk9IOb/lR3qG2uFNBKCgYUCtonRNwn5TxNalXVLpFNksoabouJi4oJHu54tidzVzd21aVejE5x/0Ga7dcwoK0UZa1cAicLIipSOujvrWb7rTlYc7DJwf/jXG6S5aokE9I/rwVjuUHwNMEzCd6oSnzN8U2OPyon0JzA5ASjckLNCU1OOCon0pzI5ESjcmLNiU1OPCanPxW3pt1ZtmQqdLtfB3eUg6lKeZfGyr+KC9rDxmC8G2xv6UMX8wMXcxdxjLiHuI94gHiIeIR4PLN+AA=="
end
end Pair54.Row.Live.High.Cache.Paired.Small
