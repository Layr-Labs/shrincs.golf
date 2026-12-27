-- 2026-12-19, Kasimir. Use complete selector groups under the revised signing limit.
-- Modified 2026-12-18 by Kasimir. Link the paired verifier entry, tables and rank calls.
-- Modified 2026-12-18 by Kasimir. Link layer-zero dispatch with both 366-word extensions.
-- Modified 2026-12-18 by Kasimir. Added the paired middle-rank
-- Modified 2026-12-17 (Yukon, pad chain): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.CodeWDigA
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW.Dig
variable {p : Par}
def Pos.leafAt (x : Pos p) : Nat → Nat | 0 => x.lf0.val | 1 => x.lf1.val | 2 => x.lf2.val | _ => x.lf3.val
def Pos.nat (x : Pos p) : Nat := x.lf0.val + x.lf1.val * 2 ^ 9 + x.lf2.val * 2 ^ 19 + x.lf3.val * 2 ^ 28
def Pos.uLog (x : Pos p) : Nat := 4 + x.sh
def Pos.U (x : Pos p) : Nat := 2 ^ x.uLog
def Good.owner (g : Good p) (r : Nat) : Nat := CodeW.owner g.pos.U g.ch r
end ShrincsGolfCandidate.CodeW.Dig
namespace ShrincsGolfCandidate.CodeW.Dig.M
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
set_option maxRecDepth 8000
proof_archive 3662 "pVbLbttGFN37Ky5Q1CAblSUpyqYdy0Bit0UAuw3coFkEDkFphpyJKVIhRw8jCNBV0e6KbrrMpov2O/on/pLeOyRFWg/LdhY253HPuY85c0eMR6DCwessZ88UGDiEQziThYIfQmWCIXGqR/oDh30waNfKwzTm4JtWlCUsByOapPAO5tA/Jjor5uoUDB++AglP4J0JNn7c3h4uzHGywxq363w0EY0ke4UxSY3I7Vf3wWizGuLcD+K0Id49MV4JKlQ+GapJzuFcR0uFLBBxHg6FTPlPKlScGF7m2Rhmgud8BzBIXLn57Rcs0BF03Q4UVLRzPgLjuVQ/86GVReRyzwPDnkcR9yKqoS6paUIfVqya6kiTHDgPdNDb6sBZcuA90MPedg/eLRd4+g9zER3sb3GhGn4leJYjVX1q1hXnY/hQgFo6vI9gCFqqT7fAiyFGVWRpB+y5a9s23Pz+N6Rw8+uf+P8IXHhLDmmqNgadUozFHdtm2y8JEKty8+kfum4ShKT7RqEEYAyuIRvxODRbQ9NSeFELNLFQbwQwO0gAj4A7nwn3PgtPQtD4m0//tu7bqYx5oV6kunirV86Icen7LGMw3rNXbuA4I8Si+Pbcsbn9BVZ9VTWxhcZWGiqEJTyMqqNP8Ji9LZpEUr9SZLJekSU50eIRJyT7bJbaS6E5zobQEI7mPAebkJOzLF5B+nclRYgyqykvqrxyzMvpbUvMs+urlm9KbCh0XmhQZsXzB7rwt7ook9cOZnivG/5D+E6m9/DRa9KwpmFyRyozhn7IRj8TTGvvQr+D1ZNpkPl/f1UvRh/elOdvd/Q5uLbZqQunV3r7vnm5Ew4GOZ8Ci1+iHo0QuUrv9FxqzeIyypf4UO50ZpBd4TxskCcik0O+DlztIHZYjsYaSfHTwaAxNt2VN05G+nxcwA6ZQreH9fGoPsCTgoPXxXkX54j8GlxzwXYRztbFUJGymPZD+BLct76zaL4EDLCmq8gPVWDUfWlYSoYYjUXKoVkJDA+tDiGEb3TzrRPMySXO82ySsjNSRh8G16gXgZIHkSBhY/qkMaN27julNUxS+qHTGGqjp1CME6kCGRVw9PS4bFv0Ms7gTRVNBx+APygLa5SxYDRJglzGQgVMToOCJ1G5P85mQchYpzHEvywK2JRRc6RtHAb4xUxEUnbRNagV+ssqmrJculYdVG4UkIxETttDoSVcH09ZO/egGpDkNhayD0HFTxGQT/rj7/UHg1lKrhAU/wHW+DZrv1X/ptRtm+q7tt6XCykJGQykwks0xyOlR560MoejI+zS+3B8fAyOj85we3d3d/WOU2rOPkrawR5AIAz1tlRoOrdkcabqJa49rDaMuaWySveYEVWobRHozU6NKrh6LZkSWLnLmnhE0DBlAT46FBW9iowPJcNnTVRFp+LyS0CDUbUyoiInGoPBtzHNq0ouwvE4ua7d43mh1HRIGEHFNJgGrVDJIFEtkkXs5fakEDJSFyS9pR29ccYjVap0MUVPrRWNrIWDeqEYy8s0zuUU33LQHVc8W3TaqlF0Xd1oT348/TbAVDPGAzEq4iCSPGGFpcIrjtVbZnE30BibeBj9bnD2zZKwu8zXfRQfvgcln7vE9/xxdG5N5y/xnWwH9+pYnCXs6T2w/qIu/wM="
shrincs_block dhSymD := symRun {} dhD 0x1000#64 3
shrincs_block finishSym := symRun {} finishCode 0x1000#64 7
private theorem finishInd : allPcIndep finishCode = true := rfl
shrincs_block dhSymA := symRun {} dhA 0x1000#64 50
shrincs_block dhSymA2 := symRun {} dhA2 0x1000#64 50
shrincs_block dhSymA3 := symRun {} dhA3 0x1000#64 50
shrincs_block dhSymB := symRun {} dhB 0x1000#64 50
shrincs_block dhSymC := symRun {} dhC 0x1000#64 50
proof_archive 3987 "tVfLbttGFN3nKy4QNBBrV+XMUHyksgHJ6aKA0WaVLgxb4GPGJEyLqkhZMZru26/IpkDb3/KX9M6D5FCPOAFarebMfd9z59JerYuHuOHQ5Lxa83vI8h+W2QxeQ1yWb1M88xXezeAMmvWGw+szWIvyxeqgFd0zo59lx/bs2OfYzXfN5p9jdbFrdbFj1WqvqnpRNjB6jwZvqxpWvuvg8f24FO74IS5hChNC4en3v9QdMXdR1N/RA3rM3Hl4hxGfPv6tPdJT48YcaHtgY/r08Z8urWq9WMYN/DoDWf+PcfMbjO70yYFRLo936N73JJIqc0QUbuBOXiCewdcaw0knk9qvXwD+5kXzjqfjSqA/vEaNDx8+7N3OYDqdooezPclojm67EI4sMXlEz3n8wCEnEmP6ixLL4L8s4ixbVGJR54XATidSOnMgn6PBegtX6HOsZJdcNKh/DRgkJ0Za56VqxR1g1aPkEap7fhs71yiOV6vysc0N42CMpkJv6MMYG5m+rdankDwsVBFGES0k+Z3X/0IhJ9eD6ZKDMIohgRSynsFYDqgeGgmxKaih5krCFGHaS6VdpqepZXA02uUkPshhojiMnIPCVAnJEWmmpDSEMxVxf2qwqhMMoKcgwnNqzkSCzAAa9vMhOTGjHammZTwtMu5YDRz00uiSL1HGhJ9V7hnaXFa3mqLEpmeHjwME+C+xA98gD4WAPS4SZ7zBsYh8V2qZzYMhlzDCxwE/V+vMAV7WHHDbnMBBH5n2wQh93odznCNP+q9zXIbVViaEZZ1Ai9E5xhnyU+coeLYi3V7Ztam8dECsq3v5OFBL0bDTd0PHqUrzcIjdgtsQsvFMNv6LQwzLPgNsszw+/fEnQtVKYjqofeOH4XRoqRqkLeVRWmZHLK/b/Xcr6Rkdj+Vof6ZzWuZqGdFMQL0qi2ZRiBqm353rGjvv1Hg/ko/xbpr2Bd4l97fkFAPISpLHRRrXvFbbvMtV6vcSal6FjCMldXG/gmqJO/kqR0c5fto0Jws5ux0QMSZzikma63lVlWN1KT8W+g6F6uZaObY/2NV26eoHu4VN/2C3eNxa37lR7uGNpzq0kdBHuFHQP/YV3ML5+TnQCF69eoWPLPQ8P/A8N2CBG00mxCcTOZhyKe5v342jvzLwlQp/c4Nb8LAD59D3dAvf6mUZoQN52Ow+SrPcIsi33aThXzPwf6V5KEuVGC490icHUCwbvkZCzFRsFGOaapM88hkvM5X/5tg+zriAi5/efL9AywqHJL+vbxei4GWGX1CBdV4WddPuDGBUZXCFAdz3Lv4ITYKXDAcOoefSkEashTFC0UPXRVW3hyHCsIMkDjJGOkgD12WRBVnAmYImcsAJ79UJDSa8Vw8EFxYkGXeNdZs177KmqctDS9mdDCLLX0isyOjMD/1W7u369m1rlvbWugw+sZRJGrphB4kQQWBHDkTiUTuyK5KQ9vJMJGkPaSoS15JG4aBBKeMs6SHzo09IU7+1NZGHcplZHwqLxCK6vAnD7gx9h7YtNqiX4uxz15LSoKup7TYS26kLIdDabhGPeGJJeTqkPbC6zdJB+ygLJvbAiSAytiYy5dnAGfOZRR0JLClSZw+cl2XU5oLg5PPwU8o2z9hPGlpDE7g4JVYiCIXVXnRstxeZGDYoHBYR8IFyyKLBq2ITu8gsZFYZUTqA6gnaytzn9jBj84n12kPrIYiMhH7I7cj+J0Jhf7BsXyC87v7rlHtLFMuizt+JC1xcRzaVVpEK4ya+4+C/+Bc="
shrincs_block finishVfSym := symRun {} finishVfCode 0x1000#64 6
proof_archive 17802 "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"
shrincs_block dlSym4 := symRun {} dl4 0x1000#64 50
shrincs_block dlSym3 := symRun {} dl3 0x1000#64 50
proof_archive 11228 "7VpfbxvHEX/XpxggsHEXXxkej5IoOYphOXoQYJWGTaQODPVw4i25J98/7x0pK3GAAAWK9K3oF0gfCrQF+t73fBR9ks7s7d4/kqJkS5GNxsLxdpczs7OzszPzWzoVwdzLGeScJYJF4IeHsd+HXfDC8NkY2yzFsT7sQS5mDHb3QEzCjXQZl9Pmclpcmjpk3sTNZyLuw/dB5E2RAA7p/QN8n2L7D4nwfwCDj7H9JPHZ4xwKshSeDL8+cH02xlGXR9nUnQQs9DMTDAEjSJDh916OPS6wKeBL6FFnhJ0RdeCPsNWnEaJMcGTT7pkbgP+MDEeOvDEPYvYix7URVUoaZB187eHcD2A/yL9h404ywUlQEBh9+By2bJNo7S1JO2X5czaFzlvs7y0ydN/a/W4XRQ2QU0jG/Saf013L1zOVzrw157IpRzRHb9AkxP4iZWLCrpR78dOfILfgRc7STFk+gx38y/Grf0K+xiDBBC3/AGxpcNzzGE0ELMwYbHdNKQGVyJ4JljExZz68QsUtaTFLqiY/d45xTjmfVAlw1uuY1pAamKZS+FILGSP4QrpGf4F8qZ0MI6FNIAacZAT3NPM96U5tnY/Q4431jrBUr3sLeq2WNrhcWlLT6+KnHyGyIIKLv/x9rY/CxZ//dhnpoEVaqhmhFlnVwSBwco4KcG/OgB+R2x8dHA2ff+vufzs6eIHEtNZeX0cLRcls6bxrtcTt7g0+2+qvco26mjiDcTJ3JYHr+T64xGx2cuHFGRjjJJ6Kx2KKw8bJOSQRm3ryyEmFMpv4s/Po+Sx2BQuTMYa6F+dRX8dOo4hZnWx2AhjD0Pl3pBwMW4HPcHMyoMhiSGsAZEGUQhKH5/DqOctmYd5JTsJgmllKbAcPigVDGutgeNVNnmDcs+Cx74sOm3s4fqDeGIqOpWTBJhjN4OLnfz1yLXjkXvz8b/jy4VcQejFzvfGYljRlMRNeGHyHe/IGV1abFI+5lIj6PgDjsvgHvwM0cbfb/Yyi6x6gICT4vNzCUTtM3b9/H+zNFbtVc3vpMyDO4BXfOn4I7K03zsGLfTdG2n7dqsBHpW+hr92uixs1I2V5J09kxkA7vbHN1d4/mcXY4DbwHux9BWr7aXEoTErQktyCDdVn0QHugMveoLO6MSv2NYhzkcDrOfDX87YL1X3maYDKoQgXHVp34yR3aSgO0FMS4U48DMzHtF1amBh7GcuoC2dBzukswjv5Sb5Tm2q561nyxFrakHi63O+YSArNf/mv2kPea/Xt6rwvJlI0/iUnezHo19zGrvymdeIHG/UTggcks+mQYN7TuyEaaYoskIFL69sqCOsPj/B0bcgVLd3RdGyh6/yVDtnxZXumLbkfxMNUtZ9EadmWk/N9i1aDsUIehDJIoeGWGaRe+awi7VVEljpT5HVUvuG7UPnk3FW+IYsrleL1RtKyg4mbJvi9BapVxc/6NsioiZsxwSLClX+1k9ySF6MTFPKo9X7ylDSyf8aFCh58pHaEPKRIOIou48kZpXKVknZgIpKISAoGHX8aUb2mmUU1qHT8cRJFBU8iloQsg+iixHfDvKlyU5p2elGTx7TyvUFd+yL+yQzKPB/tMoVGqJIhqjhTFKsVYxGEWge2yCMyMGhLc5Ug2ejas6ncXJ+vjBXLJ8GVLQIG5/YBg92/dcSAZfBNIgZ7ey0fLupTgQx2v8AM212FGXY+aszgXBczODXM4NweZnB+wwyfAGZw9M1JCzOg838IZnDuAjM418AMdBHwPphhew1kcNZABueOIYPz0UIG5zfI8MlBBuduIQNm6vfEDHb/0wQNzp2ABueOQIPzq4IG56ZAQ4b+N0awwOApwobDeA5Gvlipvywr/2HRklG6GBH6u114JpIUzjgTDFV4K+NMfs2KnRhbfEvZXqqKksAOfqk4ZSGztrocKmqEAk0FCRqQPtu0c0ThdPUPI1XhVfvhgWhtRUuKqLR4igzCunJterq8Nm2v8FRlbZHMYv8pcuGkyVl8rTkHa+YcklifTeSkz8aNzSUa9EMJPhZ+q1Cji3CkiUozRDw3CEort+TUfKki7MBe6qh8qGyFdhpKdSt0yoeZ/lIugyh0cN+THqMAibI+fbXggs0NEiVcqazYAs4LmFgpcyVcrLaoALmHyKAPcIaaDWURfhNgs/KECu5dC12WeuVSL23VCiuhux68Gc7yDOMyvFJnw6LDtdntmoWcJrQhZONsYjn5j5rxi5pkFk+wbNfDDyFLwyB3g0kmiysZ70sxI+kz7U3UWbqcs6xisBrAIjFk8jMvcosfzGmkeE3UYJqc0SC9RDDlebOO3jebieiR+7Cl2Ak5htaocsNKxweVHy5btvr20tW/ZufS4+/WOW7/6mFxg79ondKlaqy4l/iwQHBj9xbrZ/zw6wyZJj+WK416adzTOblexhaeWBbFvFeUPOlYaV8crJBY9cbtQb9IaIpDUSYnuRfEBFnwYGT4pPhwQva7e/X/jIGpSlBNKc2ESmE4oRQj9O0DP5TObNAbqwWO+0/NLfnZG6jZdNHMw0JhPVziJqWEhEAFAtJspFdr2XX0UcEH83iFpWTh36uMJq5iNEde7pTc5Z1OKcS8liGdliHFKkPK1/bt2rCBf3DZv/yn+uVGWnHpmkSuYCOjh2LcGSLdMzRslKvlYrTdWKKR5saREvQqYC3lUFkiaF8sDHptBKOreGkXS95+cLr3WEmpXbF25VawnQI/JU6avtlH9S19rxKVQxWOoxXrNEgPAlp6RTMF5CgFItyxKKcdF2wNjIvTgKh7JyfjNfw1kqvxfIR3rKb68qZ5dUqLLCer9tM65r2qkr1fT0mq8pfoWJzOLrkX7g1OX15HZUE8DVmexG7Gwgm4ZutChA5JV455aYr9KC/XUlx9IYh8KNdVXunkCX2qwqfSpBBV1S83IKQBGMIk+T8EDLpw/xFimpt4Y5SK6IqUo/E2crCuDhekjBZWoLEyzS+pCI0dlBCb5ftq1eF7/RjVggu05rIEuR5WKLwwli1/Ns6DJEYz0pUrDr0DuoHBiFYU+MpjKf3opLNRy2F0Nbkrs58tawZehIPiOgWDd6YM1sEIH9IVJqfrSIqbdFOGYVPebPHD9lgRS99BNhuPUbeAa4XW6LOYQQ7zWrapsDYej5fAyZB8qLJJLdCsED1D0fik+Ah8DvGJZko0qqjdvCYoRz1QhaZRkM2gy3uZe7KZid6B+UGyob2nZtVSc2laMQOjsJPMZ9xsdZVKmlzqVv4nW7q98MNvJrJKWREJ3Pmk49Nd1eYO5kbvNQPb2fgf"
shrincs_block dlSymVf := symRun {} dlVf 0x1000#64 13
proof_archive 8752 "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"
shrincs_block rkSym := symRun {} (rkCut 12 5) 0x1000#64 5
proof_archive 4533 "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"
shrincs_block dfJump := symRun {} dfA 0x1000#64 3
private theorem dfInd : allPcIndep dfA = true := rfl
shrincs_block dfLast := symRun {} (rkCut 0 7) 0x1000#64 7
proof_archive 3710 "nVfLbttGFN3nKy5QFCATlpVUUXZsy0HqepEiqQMbqBaGM6DFkUhYJCXOSKaTZtVN+xXpokBToPvu8yn+kp6Z4UtPN0mgcETdOffMnTNnbqZZtPAlJxnyNOMxBaOXvpAvkoAOyJ9MXg8x5FOyspuTuaQW7dnUJ5nNOR30KRtNHtUTWRwF9C6K/TF+pBfq+Z7eTTEepFnwnqxwiPFJGvDnkkzYlE7OfjhlAR/iLQtjMWajiE8CYT8i/LHCbHWGNaUn1Mrb+63uV72uTZmf3AgVYZMlEPzKH4ZRwi8kFlWCTFVe4eLRJzX9+0j+zIduOvrJl9TrktWlx7T31AbEAJF4i1GohgM6og69QVCJ1e5prDGX53xMbo7vfcWnu9fSfBDhrUR4iFhNObDpQCPe//YrSYcuJJ+KYomC2i0CrsSPf5GseVfL3roGW03RuETILl5nXPBswQO6dPOe4+Z7+HT2r5CjRK947iFLx/MUfA2if3+F7a2WiKjG4no1Shk1Wo/q7G+B9ErIteUM6FvqvOn08PA6PY++VtyaywPC6exsLkUUcLq0DD9HP/ZthyxDRb8YlS88E+EhwpQAGr6+A2DoL1D3tvou7uLzecIyPkmHEPWP83iKhzoQlhGiK+bXBCnvPaXvyLq+I6gXHKAeQUpqlkYkEhFmpsnkji7PuZhPpJteT6KxcApUF3vj0Jl65+KklcMwhfwdeh4EmcsXPt6fFk9o7+qwzIYUY57wzJ9EbzmFM3Bv4EIzehIoPTFHZpvm6Ru1D62WUW+fAISAx2VNpgrXagAL6cpUny5gz9r2JnWiiiDkopKxK3FABWqyMBVl6WiEaKb/quLpKl02K2KWe2XbJYdMcVhRs9q+XbQUh4u7WL9BQHMuTAsxrESPFfpmMdGammhNTtTQ00OECmFkfASHqunFzeRgRqN5QjcLCvGJKYypf0zPmJ6qGYdap3iPCr6MkAgAbJgmggk+GZHr2o3YzrbYFH7Nd2DYKyKGKpA47Kxqu7l1S0jF1ySVKhFLIkg4zdjInwh+peFuFqYeQ19woZd7G8lQb9Av+t+jw+Nmqi1nQodN/ISzhJe7etvuPiTch4yt3jBTSX3hcT+AkMe0BKwBzV2ggUD9kLJbugQ7pzx5fhCwtzxLzdIPief+EIOScPpZhDd77Bcxbnf2VzmvU2xYzXaG4JMvmce4ratoZUWqplkWxoBsdbTXiPY2R3uVWcsNZq1al0YHs2TYmWpelv06N3f6tF261MpWEbO1idmVp+92dZX3s119vMvVtamXsJWp56Wp724IHrfW3X1pf2JJVly0Z6pzwTCm+9//qG9m22iyYtDY8ZxmlSRjtfX1l4bVQVCVzxUzmYlzSPkelsP4TJlRwq/0lCiRqLyxv3WvqUv8ZV4DKQi5CXrLzuiwlaOayfX7aLm7yncV7YGrKddXU3FH3H/4yBw0JoVABTrFcLb9YmUbLta6YtXF6pi9KVGxnsaxaI4dxQh3HYTCNp1HuOyOX1P16zOmPvcf/kbOT/+aAvIVY2pUSlXImEXH6xW+VClpXFgTb16jvMhW3JDD0E/QQ2eLXhfo8Rx+ooZBtMAwX+rKj4+PqdOzdX+ptV50v31ijZQe6h9mLEFedKPhwKEKkJnDxkyHqiqQxnzs29vK2VRTRbACYf8DwRTRHBHVGjQLofYhRhnK8lvobFSMucgzM6kspyFRI0PRn/6xrLolL1wBylXsjgpLQP/9seh4YBR/0rYJRfeg/sMUr3belToR9B8="
shrincs_block dfSymB := symRun {} (rkCut 7 5) 0x1000#64 5
shrincs_block dfSymC := symRun {} (rkCut 17 3) 0x1000#64 3
private theorem dfIndB : allPcIndep (rkCut 7 5) = true := rfl
private theorem dfIndC : allPcIndep (rkCut 17 3) = true := rfl
theorem df_words {image : Image} {p : Word} (hc : CodeAt image p ranksCode) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 7)) (a : BitVec 256) (hout : HoutAt s a)
    (h5 : s.getReg .x5 = 0x1040#64) (h7 : s.getReg .x7 = 255#64) (h16 : s.getReg .x16 = 0x1470#64) :
    ∃ t, Steps image s 72 144 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = BitVec.ofNat 64 (dw a 2 / 2^9 / 255 ^ j % 255)) ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1540 + 8 * j)) = BitVec.ofNat 64 (dw a 3 / 255 ^ j % 255)) ∧ MemEqOutside [(0x1510, 0x1570)] s t := by
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 7 5 rfl (by decide) dfSymB dfIndB rfl s hpc (by
    simp only [Result.obligs, dfSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  replace r1 : RegsPreserved [.x6, .x16, .x30, .x31] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (dw a 2 / 2^9) := by
    have e : t1.getReg .x6 = s.getMem (s.getReg .x5 + 16#64) >>> 9 := v1 _
    rw [e, h5, show s.getMem (0x1040#64 + 16#64) = _ from hout_dw hout 2 (by decide), shr_nat 9 l2]
  have e16a : t1.getReg .x16 = 0x1510#64 := by
    have e : t1.getReg .x16 = s.getReg .x16 + 160#64 := v1 _
    rw [e, h16]; rfl
  have e30 : t1.getReg .x30 = 0x1540#64 := by
    rw [v1 .x30]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e31 : t1.getReg .x31 = 0x1570#64 := by
    rw [v1 .x31]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e7 : t1.getReg .x7 = 255#64 := (r1 .x7 (by decide)).trans h7
  obtain ⟨t2, s2, p2, r2, e16, w2, m2⟩ := rk_loop hc 0x1540 (by decide) 5 0x1510 _ rfl rfl (by omega) t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dfSymB.res, E.eval])))
    e16a e30 e7 e6
  have g5 : t2.getReg .x5 = 0x1040#64 := (r2 .x5 (by decide)).trans ((r1 .x5 (by decide)).trans h5)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 17 3 rfl (by decide) dfSymC dfIndC rfl t2 p2 (by
    simp only [Result.obligs, dfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5]; decide)
  replace r3 : RegsPreserved [.x6, .x30] t2 t3 := r3 _ rfl
  have f6 : t3.getReg .x6 = BitVec.ofNat 64 (dw a 3) := by
    have e : t3.getReg .x6 = t2.getMem (t2.getReg .x5 + 24#64) := v3 _
    rw [e, g5, m2 _ (by decide), m1, show s.getMem (0x1040#64 + 24#64) = _ from hout_dw hout 3 (by decide)]
  have f30 : t3.getReg .x30 = 0x1570#64 := by
    have e : t3.getReg .x30 = t2.getReg .x30 + 48#64 := v3 _
    rw [e, r2 _ (by decide), e30]; rfl
  have q3 : t3.pc = p + BitVec.ofNat 64 (4 * 12) := by
    rw [p3]; simp only [dfSymC.res, E.eval, CmpOp.eval, e16, (r2 .x31 (by decide)).trans e31]
    exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t4, s4, p4, r4, f16, w4, m4⟩ := rk_loop hc 0x1570 (by decide) 5 0x1540 _ rfl rfl l3 t3 q3
    ((r3 _ (by decide)).trans e16) f30 ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e7)) f6
  have k5 : t4.getReg .x5 = 0x1040#64 := (r4 .x5 (by decide)).trans ((r3 .x5 (by decide)).trans g5)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := read_block hc 17 3 rfl (by decide) dfSymC dfIndC rfl t4 p4 (by
    simp only [Result.obligs, dfSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, k5]; decide)
  replace r5 : RegsPreserved [.x6, .x30] t4 t5 := r5 _ rfl
  have q5 : t5.pc = p + BitVec.ofNat 64 (4 * 20) := by
    rw [p5]; simp only [dfSymC.res, E.eval, CmpOp.eval, f16, (r4 .x31 (by decide)).trans ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans e31))]
    exact bv_reloc_off p _ _ _ (by decide)
  have r15 : RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t5 := (((r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  refine ⟨_, (((((s1.trans s2).trans s3).trans s4).trans s5).trans (Steps.of_ret hc 20 rfl t5 q5)).of_eq rfl rfl, ?_, fun r h => MachineState.getReg_setPC.trans (r15 r h), fun j hj => ?_, fun j hj => (m5 _).trans (w4 j (by omega)), fun m hm => ?_⟩
  · change t5.getReg .x1 &&& ~~~1#64 = _
    rw [r15 _ (by decide)]
  · refine Eq.trans ?_ (w2 j (by omega))
    refine (m5 _).trans ((m4 _ fun r hr => ?_).trans (m3 _))
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    refine (m5 m).trans (((m4 m fun r hr => ?_).trans (m3 m)).trans ((m2 m fun r hr => ?_).trans (m1 m))) <;> (rw [List.mem_singleton.1 hr]; simp only; omega)
theorem decodeHmsgFields_run {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fields)
    (hf : CodeAt image (p + 0x17e8#64) finishCode) (hrk : CodeAt image (p + 0x1804#64) ranksCode)
    (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (gd : Good p60) (carry : Nat) (hout : HoutAt s a) (hgd : dec ok60 a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 269 ∧ cyc ≤ 353 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ DigestInMem t gd := by
  obtain rfl : gd = ⟨dgPos a, dgChoice a⟩ := by
    rw [dec] at hgd
    split_ifs at hgd
    exact (Prod.mk.inj (Option.some.inj hgd)).1.symm
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : leafRaw a < 2 ^ 81 := Nat.mod_lt _ (by decide)
  have hu : (dgPos a).uLog ≤ 6 := by simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold Pos.U; positivity⟩
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + leafRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g5, g31, g14, g15, g16⟩ := dh_lf1 hc s hpc a hout
  obtain ⟨x, sx, px, rx, mx, H2, e6, e28⟩ := dh_store hc t1 p1 a g31 g14 g15 g16
    ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t2, sf, p2, rf, mf, k0, k1', e16, e17, e30⟩ := finish_digest hc hf x px a
    ((rx _ (by decide)).trans g5) ((rx _ (by decide)).trans g15)
    ((mx _ (by decide)).trans ((m1 _).trans (hout_dw hout 2 (by decide))))
  have s2 := sx.trans sf
  have r2 : RegsPreserved [.x6,.x7,.x16,.x17,.x28,.x29,.x30] t1 t2 := rx.trans rf (by decide) (by decide)
  have m2 : MemEqOutside [(0x10e0,0x1120),(0x1500,0x1510)] t1 t2 := fun m hm =>
    (mf m (fun r h => hm r (List.mem_cons_of_mem _ h))).trans
      (mx m (fun r h => hm r (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self ..)))
  obtain ⟨t3, s3, p3, r3, I3, m3⟩ := leaf_loop hc (leafRaw a) hX _ hO hOs 14 0 rfl t2 p2
    ⟨e16, (rf _ (by decide)).trans e6, by rw [rf _ (by decide), e28, hO0], e17, fun _ => e30,
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  obtain ⟨t4, s4, p4, r4, h7, w14, o14, k14, m4⟩ := df_mid hc hrk t3 p3 (dw a 1) l1 I3.x16
    (by rw [r3 _ (by decide), r2 _ (by decide), g15])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  have hout4 : HoutAt t4 a := fun i hi => (M4 _ (by interval_cases i <;> decide)).trans (hout i hi)
  obtain ⟨t5, s5, p5, r5, w5, w6, m5⟩ := df_words hrk t4 p4 a hout4
    (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), g5]) h7 ((r4 _ (by decide)).trans I3.x16)
  have r04 : RegsPreserved leafClob s t4 := ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = x.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3, mf] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h => m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14, q2, q3⟩ := digestRanks a
  refine ⟨t5, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ⟨by rw [p5, r04 _ (by decide)], r05, fun m hm => ?_⟩, ?_⟩
  · omega
  · omega
  · exact (hi m (by have h := hm (0x1400, 0x1578) (by simp [digestRange]); simp only at h; omega)).trans (M4 m hm)
  refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => ?_, ?_, (low 0x1118 (by decide)).trans H2.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [low _ (by omega)]
    exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [leaf_val a hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8*r)) = BitVec.ofNat 64 ((dgChoice a).wd ⟨r, hr⟩).val
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · exact (hi 0x1500#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k0.trans (congrArg (BitVec.ofNat 64) q0.symm))))
    · exact (hi 0x1508#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k1'.trans (congrArg (BitVec.ofNat 64) q1.symm))))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [show 0x1500 + 8*(2+j) = 0x1510 + 8*j by omega, w5 j (by omega), ← q2 j (by omega)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [show 0x1500 + 8*(8+j) = 0x1540 + 8*j by omega, w6 j (by omega), ← q3 j (by omega)]
    · exact (hi 0x1570#64 (by decide)).trans (k14.trans (congrArg (BitVec.ofNat 64) q14.symm))
end ShrincsGolfCandidate.CodeW.Dig.M
-- 2026-12-18, Kasimir. Paired input in the four-word machine view.
-- SkelCodec in PR 1008, 95b69c39d6fd (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.S2769.Machine.Mid
open CodeW.Paired (answerE allowed readAll out)
open CodeW.Dig.M (dgRaw dgF1 dgF2 dgF3 dgV1 dgV3 dg_fields dw dw_lt)
open PairedVerify (Item)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
proof_archive 2194 "jVXBjts2EL3vV8zFqOWosklZsr3pBkiApA2wKYIkyCVoBFqiLCYypUi0Le8HBP2A3nNs+wW951P2SzKUKFlee4s9mEvNPL7hzDzORjyGT5mQCoYMLuGZUO95CNTzLbi8gmj1ggCDMRB3Sr2ZByPwPc/14ZF2ubWLzsl0Nl3M/BmZ+J5/ESHjKsui/yP8BehsOp/Npj5dUA9u//zbXEK7iEvn8wnxJ5NJTSYUX5+SDRM0sDTNdjwChuTwUuMury4Abr/9M8w2mFLBWfQ0TZE2sSyH2EcGhzrk9tu/FyrhWYFHY8HTqDxzbWQENMtyx4vnGMshzpaloLN5w3bIpe/f91Ptdyro8kXACUkD2jcgei/LTQPQtcb6LffIky0VE1JnWdl7+8ZWmEVT3MDkwBBV7OCD8f+BnylXIDWKOSr7nSk0JWzLIUEjOrAjHzHbBiDKa+0PEyZXHOSAfvSn2PL6zwiGcqx3aKV+baX+yNjG+gMXd47ehWXh3YMu+R5koCGtE+6exWWBCM+773iHGrcoRJRinUMm0z18iHZ200CHV6pgoboulz8Fddo2/pwyEbF6I1aJCviXIBLbIM92tafg0SbkrzapXcc8mF4bgAZnkuuKbmScpRHWjikY6bas+Yp1ajLSDEQcn5HUQblw+/Wv5r0cGlw3BpsvIm061kReZDkv1LEOfrYrO7BvjA56IjB3bKO95SkPVVb8yhR3WBjyXBmlMFlfNSh0VZrY9hF6hQtGudGZF3Ha5Rmyotg/4Hk2+j/zKmkjdOxiOwIGsJjj4z+j93vzNFI9ufHpg+rYG9Xo3M/n+bhOMy/EVvO06ZZszVEtOCYq2GOKv717nZWWedz4XTlpPDH57Ns9lmNpfKTnq/fmbGj8tOen5mxkfG7P5zY+dGhDV6qQlbyE6rHZ7E2G9S2d9WdHyE/Pv+gW8gqfhS7pCyH1KwFmQ7tdHrbhYRv1Z2WJCo10HYQSmXxw++tRXs9eXUI9sfBed4W/xKvfaW83vE6msHFWpw+lHsF3ptxhZOuIGMchHaIyxTQjuwXQA2RLNMnYI1T/BoTOcfzhOkItDLp/kQNwF1bN8570UmsakUg7qWztQn01A6Mld/vkY6QdED1eiX9MP0b6+tMzQdz7g7i9ICzPcTS28kXD9/+MCMJMroqnxQqGaBoARrewXucRuQg/X3MWA7GwHOcx8UaiIq+e4DLWbA/mdJHTvfgB"
end ShrincsGolfCandidate.S2769.Machine.Mid
-- 2026-12-18, Kasimir. The paired ranks change no owner or leaf bit.
-- The old leaf extractor remains justified by CodeWDigB from PR 1008.
namespace ShrincsGolfCandidate.S2769.Machine.Mid
open CodeW.Paired (allowed answerE leaves_at start)
open CodeW.Dig.M (dgRaw)
open PairedVerify (Item)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
proof_archive 2419 "tVbbbtNAEH3vV8xLJAdMUjsXlZb0gQISEkIICXhAabSxJ/EKZzdaOzfUD4Cv6AsS5Qt451PyJczu+pKL0wsSD3X3MnNmPHPmOGmEUuEEEjbBwQwcBqfwnKcfMQC/062DE9EBi2O5wBBYnTYOT8meQVRvBFFjBj1wwvFFJHmAZEAHpz0Yro4A2HQar+AVFw1cprQPIibGSCFEskD1Uht7jTmLoQkdzy+enn+in12oQbdN6OH4PVtQvCb4l/5Tc0pgagGfnRHHOEwMUP8M5ATH7Giq+JylCCGOYMqCL5S2I4BT4m9ZSvn3yFkcCtnUIbOVycDpti+pCvr8ktvYeYA0q9yUcXV33ZwiAyfSSw7PgMxOKRvYKWmMbASO/9h/xOu71d26W3/7edC9dYt7dpf3KWJzBNRbup5jMmDpFiSsr2+4G/H19a/cerjHg52k88rv9VoX8UTHwoaXo4UH0Fr3QGtaNPMilhVJJBdgXPXb24wee2RhCUJEwSULUkrAz3g0dEN3i0vZ+YUM8VPDVs+k5ELFUchHg6lMwDGBTTzqrdcpItZdk9u2XavCrl8OyWCf+PqfDf+Cj01s4ltR8lpxq+RMhG/2SHJ/xNYhRHtBaDMxknGYt2UfYtONzLlIUVG7BgFLMNHUPzsHIdVkIGYTs7Gjm25qkaXAnWOlyrHSS2VKestcqcqRUAWHlM3RNkkbH1MFb8zKK1dts/Rh/f0HHVCJbeB22UtY8DQCNYqv8r9oQvB/fj9YBo0m1fSqsoFdc1ewv1IT/z1uJoOHgnvH/z969siUuAb0TTDxoCqhjk6ofVc+cpgyLrSuLd0VyZruvpFxogo4jnri15s+UaroZhUx9HyVtjk1WlunO3TAK7TV0LlhoUTLqsPV9jjIhUD1kHnYmwCLoHO045khhuN30hTow9ZcbIxENu2vCck6ZfKYkHaHWtJ4yqXom0EPZ4HekLd+YTq6gq+oJPTONxTVgLibabj250ffOCSzICAAHpFX0clDnn1jMVxl2rIhAuaCylp+3kpd0X1WZJwRKeGTKUhBv1YqND/X7Uj1gb6MuO9TWrg8crGfR94xETjWIEd/AQ=="
end ShrincsGolfCandidate.S2769.Machine.Mid
-- 2026-12-18, Kasimir. Paired nine-bit indices from four digest words.
namespace ShrincsGolfCandidate.S2769.Machine.Mid
open CodeW.Paired (answerE allowed readAll out)
open CodeW.Dig.M (dgRaw dgF1 dgF2 dgF3 dg_fields dw dw_lt)
open PairedVerify (Item weight pickMid midRank)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
proof_archive 2863 "rVbbbttGEH3PV8xLAMpZUyZFUr7ELZC2AQI0QeGH9iFwCEo7ItemlixJ6/YBRZun/kGKokDbL+h7P0Vf0tnlRUtZiWOgAiXvzs6ZmZ3LoTnOABcor7IlWGsoMYVzeBNVAzi/BEttn4I7OHL9AJ7BWm384AknUMa5xmz2MQ4cwx5u0+CqBLMC55BHogjLNKtKsGLCvqpwPgDrhpYvhYSADD0B+qRYQa6MxvbUngsON1osJMcVxGC5z9yjG3sRpQO4hNx21BKOoHaa2y5JXC3b/vxnHzkykZZz3IAHPbTboCmAyZrwSbRAiChIF7a//AGdd2Xe2D0Hx6sxkM0xjlrkpEOOesjRg8gpIc3LPtV2fgPnkDJXyqO+8uVh1VWdcDubUfUgAMty6eptNMdUwKGrEnTTpQAgyvN0rVG4qi5gmkQyRgjJTUCa4UXfw/qeh9H/56EU8xwyScpvdWGZaim2RBEnFcvF9Pa14Iza5iqSt+yrjOMP9nfUechtlFjEayZmYZ6VELWLCau7ZBZKjGHaijnjOBUcQ/wxnEVpSQUxJFVxR0lnK6btqR17kWWprTVbBXWkBdfkoY4/L8QiqhDaoZgmd/K2DCeiAmvSDpQlulWiloJ6pBuPiUqJB0Nw34mmzBNj12ZUyAoLSnc4jUoslYmLL0BmxTyUd3O9+XRAa5I9IiL31PHG3tk4GDsnAc3SUE1UHZIftCEakseGaZII8rCg4hKNqLF8IarvcaqMquBIEKVptkQO0QNhK56JVSCCiIgmPOmkayXlS5K5OrNn3cmmOxl1Ms2ElwRSqt5pXYv7lCVUx+9Id6izMdDog0Sl9Tu+NdXb3GWTKiLi3H7465iFLFmzZLP98Lc6nglMObX4nhKuGW5Y2CjxODT01E1mmsojWS6x+IbyVzOhyWSW1SZr0JAzGRYsEWRz0FAxube7ZOz1KtkvZqnJE5+2uCPz2upDjda3v/kM+65hf/NI+6j25mutc2U4IWW+4yziQyRJsYS3E+KODTMIIKT+TAQzJ/CjouvW0p2cZSmn0hmWdSs01c6zZbjBImM0BjYXizCT2IFxFU3Vqp0u5DF+7mydGy1rXPwEmgFxdNmdMWXOd9y9HjcADnSz9pCm17ftqur4buDr4vgH5iI5YYlDj0fz0bZ9/Ur4WsT2a8pHjGV1pS/cH5ZEsmRloPYmRe5PitNMijqs1KEc0l3013FPh04wDDz1S48VeO+CwdAzuoggz9Xdj9T9d+9Efaz+zZJ0TDR0dt+rKL+ttG7TB9XuRVngTEhUl/kyZPqpu/Hff3STbH/6FZKTaw1u3rZVUwHFDVeRSrRO85n+4zf16XkDeVF3nLzeOTYdOHsOhh93EDgHHehehe3737X8oA+v5+QegdkrMuyMPNcf++RppNw5I19H8dLRQey6SFvSV1p1V/oP"
end ShrincsGolfCandidate.S2769.Machine.Mid
-- 2026-12-18, Kasimir. Paired input acceptance at the unchanged entry PC.
-- Reuse the leaf-position and return proofs from CodeWDigA in PR 1008,
-- 95b69c39d6fd (PiHiker from matejbester PR 974). All second and third
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Gate
open CodeW.Dig (pick)
open CodeW.Dig.M (dgRaw dgF1 dgF3 dgV3 dgV3_lt dg_fields dw dw_lt hout_dw
  read_block shr_nat shl_nat and_nat)
open CodeW.Paired (allowed readAll out)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
set_option maxRecDepth 8000
proof_archive 1500 "lVRLbtswEN3rFASysYPCGJLiRwGycBonAVL3AxvdFIUhycPYMBIHlhDkCLlJ79WTdBRbEqlaAazd6M17b2bI4RId+/zterLIV5hvFqvH4oFdsC/romSDq3X5E3MmxZBdXLJfEWPwCvRxkZkzKT5VYQzCikTWITgnpKxRpa0EyVvUEhOakKdGGQ8FKaV9D/dW1hgjdJtObAueWJNehcIYhbJNBuTYakuwCtsy+RLhkLy34hCIaYOhc8cKjcq8ukXmvLoSp3RjxZ3T7hDurYShRpO+um0XReOhEAddcbJCf/jo0Lfy2qRQcwvgp6vAqvo090ekbTOCOJSizIb7bsWlDdhUd3AauQbtsTmZ+wcPlkbuF3IU/R2lWbbDF3Y3nd0ursazCV3Vr2lZ3U4uY6GMCjJ+8BYXEBuZBPC9z1YqEQE6b9GEeoNoWW3K9qkox7QaBaHTNF+tn3BWpiXShrDvu+0zpdM8itEDllN8pPJpH2gLznTMLtl+n0ZbV+nSn0Fd5Xnb0ZD9ffvzv4SB4xLtJI7TPnS+r43nPa72I9d59Lxbv1DvrJpMvhn3vBud12VUphtktkO+7iEPuuxlNWQ7PK4yOUmF64MMNx2dm5N0pDzoyI7M7Wkyukfm7iSZGOquon8="
shrincs_block ckSymA := symRun {} ckA 0x1000#64 30
shrincs_block ckSymD := symRun {} ckD 0x1000#64 30
shrincs_block ckSymE := symRun {} ckE 0x1000#64 30
shrincs_block ckSymF := symRun {} ckF 0x1000#64 30
shrincs_block ckSymG := symRun {} ckG 0x1000#64 30
shrincs_block ckSymH := symRun {} ckH 0x1000#64 30
proof_archive 21426 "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"
end ShrincsGolfCandidate.S2769.Machine.Mid.Gate
-- 2026-12-18, Kasimir. One selector bit per pair of rank bytes.
-- from PR 1008, 95b69c39d6fd (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
open CodeW.Dig.M (dw dw_lt hout_dw read_block shr_nat shl_nat and_nat)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def code : List (BitVec 32) := [
  0x0a080813#32, 0x0102b303#32, 0x00935313#32, 0x0182b383#32, 0x03035e13#32, 0x06080f13#32,
  0x10000f93#32, 0x001e7e93#32, 0x008e9e93#32, 0x0ff37293#32, 0x005e82b3#32, 0x00583023#32,
  0x41df8eb3#32, 0x0ff3f293#32, 0x005e82b3#32, 0x00583423#32, 0x001e5e13#32, 0x00835313#32,
  0x0083d393#32, 0x01080813#32, 0xfde866e3#32, 0x00008067#32]
private def initCode := code.take 7
private def stepCode := (code.drop 7).take 14
shrincs_block initSym := symRun {} initCode 0x1000#64 7
shrincs_block stepSym := symRun {} stepCode 0x1000#64 14
proof_archive 3259 "lVbbbttGEH33VwwQ2CBtWjHli1TfAinwQ4C4DuyihmzYBEWuRCIUKZO0bCkNUKRAkb4V/YH0re0X9L2foi/pmd0lJVFGAtumuZfZ2ZnZc85ymIYjNxeUByJJxYDCOMzfxD7tkxtF7zw0xVAOvk58QUeUp/eC9o8o7UUrw8raLBfDpbU8+MRat9tNxYguud8O8x+FV0t637s57e2s+KJHD2mYiwyu3oZZTueiz4bXtcddq/a4h6eBx+ZGvcn/vrtZKaMI434k6EM4cPvYjt7w+yN9GKJ9maT+RzICD20OqpWTMhuSh665QvgxWtShK2rDBgGZMG810W7RKjWRxZYckQOHtPVo7za29LpgjNEORuu3eztsNUH/aq7fRb9d9NUaTvHU9YIwFhc5islmQw4vq+F1hMA2UCRjZ71hFrvYe3K6L3IuC5cBdpfU4qXbW4tz6B/pIF+UewbbdsXKhlV9d++FCrPeXJyuN+UG7WJ5ZX+1fYdXNhZnGnLmyqR9uXL6+RfKLboAIjJd94zsHf7LMfkX5Ys50zqFPWptIMGi0oy1mBokokxQ3TZ5mfRNjJHsXSoykY6EX+AnKz1Xy2Ww3/n1eTUjo/MSNTGr61VSxtWTk7pURvtlfcn3KcBpyHOSJmIk4vPkAYBpz7nRRoiuaWrDxPfZ7krbaZfTzz/TwKIBTX/7k0+fpr/+UfbkcjlSOh3AWTbrgE3dMVwF7khQcMpgPz05PTvvOO3ODycXjIfb+k7BVm0HJmIgGw/O72MnFVHiSXpfjGfcNxStatl9l0CzBh+u0R2TL7wQBDNxIoxvQ25OIOtgSEkcjen6XGT3UV5LulHYzyztt4YDtc54qAZN0a0gifzMavl+WhMjN7JO1AvEuJFOU9EDnWj65e9XjvXKmX75hw4PjilyY+G4nscw7otYpG4UTpD8HYN2th0wKP0h0g0y5vhHmwzCrS3JJBTojiBX60VtxBO03CCbOaXxJrumqjylD3TNAR+QeHS9nLojR+qf4/o+OTAs/bJCGItsXFtbI1tGcXh4SAXkVuvrEpLF0ZLaBAKZBcCPwSu0Bmpk1W/tTXColyYDPmaL3Nh3YmRlz58ZBV1Lgy4LIjnfXJjndjIQfdfU9Z8hRkyWlGaTjK+no4Mz7E2kZD6Z07ZtARcqLaVbC4lhaJZUWVmG5CzUpai9JO6nZB+owSKBx6rWcbD13d3yWDurswBVcLNDLcq5WK6g5N24KpdV51dLzhvfcj4pnANIrOMsDRvUnMGQlYEdLgKuuTLPG8cCIywCfQiskBcTqDGvr6gsCIJ54F4ZLj8gHrz+96+MvPSTJ/LtDD0LCvU7+HdTlYJ58mtyt8P4bKiarwfDosmb486bwZMBUV53C5jQ90cJC70EZYDqyEKWgOC7XV06+uIu64sZ7UfPWWrcEXcOf93grZMZRmHuhL1MKk9JcamZqHsPd5wjf+fOTtVK2RoSja20T0bvPqYHnQodHaN9fHzMLAn2zFqeunEGeQhSjYVg/Hw/jaf8TJ7nBzICpVlyZEM8tCOlB/JGEa6PUvQXVBd3SwZJlbopD0+piCK8/kIEVJ2JSBMp9ay+QlqoEEWxdxnr9NMnMrDzBrY3WUgfy/gq6HfM5wfZrAaJoCwm3fMjm9D4m5GFcZ4muLgDlLRe7rnEKnXBWwMxOAFBGJdJz4mFQqXy8X5EwfvR1zjH39w1uHAQr+7FSe7wSBxGVpI6PRcfYDLRwlXquRlKjC49hHnAlfmJRYLxP7fNU7e2rJpVOWMVcQlAnfOsb6/8Dw=="
end ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
-- 2026-12-18, Kasimir. Six pairs and their precise write footprint.
-- Adapted from CodeWDigB.rk_loop in PR 1008, 95b69c39d6fd
-- (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open CodeW.Dig.M (dw dw_lt hout_dw read_block shr_nat)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
proof_archive 2664 "tVbbbttGEH33VxwgKErGC8VSHVuw6wZy0YcATRskD4Ft2ARFrsQ1eBM5tC5JgAIFgvSt6A/kpUDbL+h7P0Vf0tklKVKXNAjg6rqzuzNz5sxF8uUIz12V5bBynOCZ6wUqli/JJWnDGuAClzhHzEc/uGTj5GwPWL7/CQrLX35HLJB3xpKeyQjWK76/3z16qGwbZ2BJ3sn4RTKFdfGo9/joRrHB80e9G32+fP8HG8Iu7f1+rZ/4vlG/3FTfo0AmGWvlnhvjtYrcsWSET/X3W7xOef0qyfy3sAKP198mvhwQymspPBY5EuNfhxKjClPAILDi/a5GcDDrPj4+wPLdbxh80dcbZn2Br9G7OTo0wmVbOG8JK+ubrGrGUo+tpdjXQR4+PLaNtqHihRyjM+seGQIGK0Non351sAL3oPLcPu3yKfP1oIVjTb3XN8bPNxVLnxeb28dm+7IV088ggZck07yilGune1jSZreXpNMM2gi3123SD7CT/Hkmc5ndSR/TTJHM2WCpWhYmoSlDvcvl8t3kx4Jy5UtcWQNRcmFfG72TMwznbFzFlCWIzcovPFJJzPpTRQFvvcFC8unZNwZFebV2EgwQ9BHMESwQDNkmw3cxgYch5lgYjWRIrmI0H/4kkZNISWQknOo5OxCzroho+eGvsl9MAlQ8DiW4Hld++rCGcySRHLv2J/xlU1ypkRNzRhqda7iElMoLcsQFtgFoVMS4RXDLceKJY8QIQaTFiHj5xOEXozQW/vm7jiobhVyzt6bgDZulv1UgUYokDue44onQiYrQ0VwKLbi+XwppMm12fXXnJLG8rgzImeuRRmp4qt27YeiMEzfMq1tZmRTGUm0E7h3TpwFxBA6s71XO3mXklMxSEju5DEdw7NoCczZkzyPG4FCiP5ORE9Img8FWYHrzdBX0G+SF53HtqOCeC4ZcQXNBC0HD/7Fo0iT/SNE0oAqRFyItRFaIaSGiokShIzZD2a5GuF3N4nIS220ozbLCvvOsvdQwQC4sKyOdUD7xpcc9bdsdytw4x2Rl66NXPLYzBM1Bi40+KITFBVLeygu7w7mXk91QdOR10dQqWQFLN4wDnXUE9oZoukkhUDuaa62pPDfniabqyaMf69PnXpqqzHakc9dssffdzbar4Zq6zhBkrU1teLvZOl2+JT7VXy0zoRzRaRPo6dpQqXpMtTkxDS91GU4LPtkqsC3WNCX6LSfmi0kUy3e/QtOmrX8pWmjygP9Y6NI2fzl41JW//Er/8teOTKvIlVJJpazz+tnzaH2+7K1njWqq2PLW6PuMWbZO630ba+rj9L/K4npHnv8F"
end ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
-- 2026-12-18, Kasimir. Reach the paired scan through a single jump.
-- CodeWDigB.df_words (PR 1008, 95b69c39d6fd) is the source of the
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open CodeW.Dig.M (dw dw_lt hout_dw read_block shr_nat)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def Link (image : Image) (pc : Word) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧
    CodeAt image (pc + signExtend21 off) code
private def setup := code.take 7
shrincs_block setupSym := symRun {} setup 0x1000#64 7
proof_archive 2694 "lVbbbttGEH3PVwxQwCCRBSvqajuVC9lwkRQJbMRA8mC4xIpciWx46+6SshrEL33pX+Sx7W/5SzqzS0qkWruoLyB3NNczZ2dUyqTmWoCORSFFBkroqnyTR3AKPE2vQ3wVpZXCHLSsBJzOQa7SF61FiHrwOcn4Gj+CN/T8Ap/LEA8fCxl9ASdO8f1tkn8Cq1WG7gvAH0eh/B0P4yQXNxqzcFG3RJny0HxOeuBwPJ8n+oMIYTiZkkZRaZS9xsdCgwLeOIsnxnIt9HuxBu9+gh4G9/5gPPhmOiY7f9pXwLPRGM+sxqnx8/j7b6AZ3GhRqiZfBScj+tP44R+gbXJdR3B0dAQPDw8++iEd4wgAP1XXUighaxFBKvjqIi2W6E53lK55IkmCiUz8ATjRBjgMvx3+dOI2h5HbleL/+NiFScfFO5Fd/nJVaZVEAm4d64nRYzZw70w87Nlyi+rFUvMkh8evf25YsVoxlWjBIhGyOHz8+hepxSmqxbwWEK/o7FwUkVhobyV0GAccEUcTGMCGSIC+neUWRVnJoVJJvoa4dF1PS54rQL/oKxUaSvKEsL1E1XV+ea9FHg19wAzaYD9XGXUeCZPkXG4JfnLuLbkS+Phx8RaBHpCF6xL6RYZi5SExry+gdHcFgkkGbruOWCayQm4Xcl1lItfqA0+TiISLMBRKMXEvkOdKy3PJunQk79hDFpesvGsTXWG7DJ6GIZ6iRBEpk79jZVIgMoHb1F6R8i7T1s2a2Fo9wVbTh8lO1RC3eoq4RtmfttrpkATRJkg1UWYnHnXFox4VaqY0q2tW1kzWLKsbJkjBo2CZFuEniEPs+Mx0nPqNjUWq2XtnRsPNtjM5SKsCx15aj0dR8KuQBTbJU9ssIwcNb02nijzdwu17oapUe8UyTdaKtT4RScWuSObhkGne4iKNFFtEkfREzVN2aR/ryd2rTmJSlCkPBcgasXviIlZQmzprCMxEa6ASBHe9h5vQ/ti/mHu2WYt/Gph24cUEp9fkl+BPzbA5OzuDE/JTY3TjSW7gVmAZTMXFpmO/Z8XOeI4Jr2SRAc3CABMzM3HY7Q16kUGO1/UEGbEjr5j1M511Shv9V1mz58oaju0M/ZeCsC/inoe6n+3ogEk24vC4HxPPB+A38+/5VI1ZryOE9/jYmpnMkO91janZxrfZiukOONSmDHHQrLm7R9A/YEd7GXHkNpfxmbz8HTV2Z2pqa3kInT/dJWi9jQZ9f3i2wWcHwW2FaN25Y71bhfY/JKkgV+0NOk/yq7K5TCaybc4+uH8Q3MfguJP7ye/HimayylmJD/wrNoplupksKuQ5zZTJ/9x6tjQcL+0gss2h4dY51fb7QFk3a8hZ1oEUOMcC3B54c+xvu7cOcLFY3Lm4ZajVhDgVTsTEuSBmLRoSR8pzk0XbydKkIDU4qyrHsDHMzyB2D8iPGwOXDoEWMMcxK6axVLrdpghm+9rsmWKFdWkCEncpQYKLVrvs+4AZBCighFhSxN5asx0MzEZqPZp6SNu1vSJjnC8ZGTuZNu+78FkNmYu9xDBhzHP8iqSf+jY0N6QgOpoIQbfwO/ju1Znh998="
end ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
-- 2026-12-18, Kasimir. Select the clipped HT0 catalogue and arrange
-- Uses wotsMetaAddress from PR 1008, 95b69c39d6fd, and the register
-- convention of PiHiker's UOne adapted from matejbester PR 974.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Sg
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.WDp.Dual
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev sgCore : List (BitVec 32) := Survive.unrankCoreSg
def entrySg : List (BitVec 32) := WDp.Dual.entryWith 0x2cc000ef#32 0x2b4000ef#32
structure SgAt (image : Image) : Prop where
  divmod_128_64 : CodeAt image 0x1994#64 CODE_divmod_128_64
  unrank_wots : CodeAt image 0x1dc0#64 Survive.unrankCoreSg
  unrank_half : CodeAt image 0x1d18#64 Survive.halfCode
  core_head : CodeAt image 0x19dc#64 Survive.sgCoreHead
  core_tail : CodeAt image 0x1a18#64 Survive.sgCoreTail
open ShrincsGolfCandidate.S2769.Machine.WDp (br_pc sub_imm valid8 ofNat_ult ofNat_ne ofNat_add)
proof_archive 625 "jdI9C8IwEAbg3V9xY7sU0vQDCg62oh0c/AD31F4lOLSkafz7ik0cAoH7Ac977x03KWmERuhxgOV9hgpOctYQ1VLf8QE8jaHawvxsRoWJFi+EYjNZI7pOofmyS4BFt0UZaTBZfYuiT3o1TpDFaxZj/7C1wC6UZBv8NCstzz1dU3SauuGebkiaB/SepN3ipacPFM2Z1dzTR5LOA1drKTpzszNPX0m6iN3zfAA="
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block sgDJ6 := symRun {} [0xc05ff06f#32] 0x1dd8#64 4
shrincs_block sgDH0 := symRun {} (Survive.sgCoreHead.take 2) 0x19dc#64 6
shrincs_block sgDHD := symRun {} uwQ 0x19ec#64 20
shrincs_block sgDJ45 := symRun {} [0xba5ff06f#32] 0x1e74#64 4
shrincs_block sgDT0 := symRun {} (Survive.sgCoreTail.take 2) 0x1a18#64 6
shrincs_block sgDTD := symRun {} ((Survive.sgCoreTail.drop 2).take 5) 0x1a20#64 12
shrincs_block sgDTRet := symRun {} [0x4400006f#32] 0x1a38#64 4
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwBs := symRun {} uwB 0x1000#64 30
shrincs_block uwCs := symRun {} uwC 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
shrincs_block uwRs := symRun {} uwR 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwBi : allPcIndep uwB = true := rfl
private theorem uwCi : allPcIndep uwC = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
private theorem uwRi : allPcIndep uwR = true := rfl
section
variable {image : Image} {b : Word} (hc : CodeAt image b sgCore) (s : MachineState)
include hc
proof_archive 17707 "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"
end
theorem core_run {image : Image} {b : Word} (hc : CodeAt image b sgCore) (u : Bool) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s .left → Table s (side u) → r < ∑ j ∈ Finset.range fuel, sc u (d + j) → r < 2 ^ 128 → d + fuel = HT0.target u + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (addr .left 11 d) → s.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - d)) →
    let x := find (sc u) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count 54 8 (HT0.len u) (HT0.target u - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    obtain ⟨hl,ht,hp,_,hg,hV⟩ := dims u
    obtain ⟨_,_,_,_,lb,ll,la,_⟩ := layout .left 11 (by decide)
    obtain ⟨_,_,_,_,rb,rl,ra,_⟩ := layout (side u) (HT0.len u) hl.ge
    have he : addr .left 11 d + 8 ≤ 2 ^ 24 ∧ addr .left 11 d % 8 = 0 ∧ addr (side u) (HT0.len u) (HT0.target u - d) + 8 ≤ 2 ^ 24 ∧ addr (side u) (HT0.len u) (HT0.target u - d) % 8 = 0 ∧ 8 ≤ addr (side u) (HT0.len u) (HT0.target u - d) := by
      unfold addr; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run hc s hpc (x := count 54 0 11 d) (y := count 54 8 (HT0.len u) (HT0.target u - d)) hr128
      (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _) (count_lt64 (w := 54) (k := HT0.len u) le_rfl (by omega) 8 _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8]; exact hdp 11 (by decide) d (by change d ≤ 448; omega) (Or.inl rfl))
      (by
        rw [h9]
        have e := hright (HT0.len u) hl.ge (HT0.target u - d) (by omega) (Or.inl hl.symm)
        rw [hp] at e
        exact e) h11 h12
    change t1.pc = if r < sc u d then _ else _ at p1
    by_cases hlt : r < sc u d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc u) fuel (d + 1) (r - sc u d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc u d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := core_run hc u fuel (d + 1) (r - sc u d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩
-- Adapted 2026-12-18 by Kasimir from WotsDpUnrank in PR 1008, 95b69c39d6fd.
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
set_option maxRecDepth 8000
proof_archive 18789 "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"
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Sg
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Clip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (goodLimit)
open WDp (ofNat_add ofNat_ult)
open WDp.Dual (low high entryPC)
open Survive (wotsMetaAddress)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
proof_archive 1823 "1VXNbtNAEL7nKUaqkGwauWsncZzSHkAgcUgrpCJAilJrba+zqzp2sDdJC+LOW/QIPAF3HqVPwqzXf3Ek7pzi3fm+me+bmVVoEORsB5sQzuFjlkdwfgnk3pkE5MQdD6iO5qzYrtkBwvZi7wARb4seYjYdK0TEYgizSAXnopBgvBLyAwth5JgKuBgAgolNCHGC6cnIGeKRTonjObNRdSRkMiFjtz56ZBLHxI3VUbNJHDste+J5TjAiNXwyw8wjr03mTgI2GrVsO8Ro0ManrtsWI9OQeKSREjKvrr2srKWFpKkslJmbbb4TO2btsQvF/A0sVlkWzcVayCE0n3AGzq071vR5RiMWgYF0uKIhFym7kVSysjeFtWLyiq2xLhpEW9hPuIQk23eyPX3/gTZ60BnRUC5WvMUOJGdZjqBStJ+wFKs2Biw8ryRHlu2q6sED5HtYNPFh356vCcsXkMdJkzvRjr72HX0Dg+NVneM1lfSl7LSv9giFqVZFZ1FdRXdPjz85EDC6klR1LB2xUETMHAIH+1+Ap8dfjcScpne+ZGoZBda6ptJEcepTwAVc+2/ffwKCKrAyqAD2UJjWNpHVoW3+aQlBkIjBUHOpcQczMrGnMt8yQAEpGPa5eiUmsASfDDFVVItUci66tHIKWILTHYNirc5cWBL1F7gyHGtUYpHmwC3YzlSNrbJcE8OtRGut6Barp6zhiN6mcZZEemnQQM1XT7d6tVYWY7cAd6s22r/vmq6a05h7pva+67C8KG2qDYJydmyp1lmsN5ClyQMsNNtnn33VQvwt45tESF/EBewFrixPJF7++Q0hp+mKHasyxFlZqhRdz+wI1OjSYDiFPsRWw/LLBEpree/TKBqC/ixbgi3N1mxFzc7nsuQED35IC1YAr3atfZoqjAZU1kPHwIe9i37WI1pM1WZ1efrmkFjRUL3/heXZ/2eh+u+h8h0Yaf2OcZfwz+x4csb4eWrWlDinKzAoBB2Wof6krCjPNkBNS9I7BsHgLw=="
shrincs_block first3 := symRun {} (frag 0 3) (atP 0) 12
shrincs_block normal := symRun {} (frag 3 1) (atP 3) 12
shrincs_block cmp6 := symRun {} (frag 4 6) (atP 4) 12
shrincs_block extra2 := symRun {} (frag 10 2) (atP 10) 12
shrincs_block end1 := symRun {} (frag 11 1) (atP 11) 12
def clob : List Reg := [.x1,.x5,.x6,.x7,.x28]
section
variable {image : Image} (hc : CodeAt image pc code)
include hc
proof_archive 3844 "1Vbdbts2FL7PUxxgNxJKCJKTZknadCiKDrtomyIp0AGBIVAybQnRX0UqsXs1YDfdU2QXA9Y9we73KHmSfSQl27IdJ8iCDYuQhOT5IXm+75xDlYiyFjllfCZqciQd0VseJ2khzhRXwiUnqbAmvSqmY6pid4fw42RY+z4taE8rTI3CRKhTMSFvGvjQvCqVfCsUfzka1UJKylw6MqY3X34mxehMiUpSmvOJIEm7+BREv5OyGznpmDLvkmcY+6QSURBX72mPRCaFGe66Wt+4JMLG8j32EfWlGNG5N306hFfr8ebLT8QZHOOAb3FTDpdyMTk6pmgGNwm/FJToqZzlp00RyrIpRjROa6l2yXlVjsRL5ckmoiTGkbAUzWgk4nQkXBebJZWNDFZlmldUFtmMzk+FbDLllVGWTiSzzjwclJ3oFY9n2VBHtBZjRJxurr+GLGHfhexslpv4Q3f5ZvU4w1ZL4lzkrz+F5Tgs0qyT3lz/AZfrh1ClsQmrePkgrz2BMLNXeXVS2WEyHcIeBwpjLgWgo+fPXrRX3VEtX5J0kjyYMHpi0b355VfyH4dDe/h6HPKnweHh3jf7e/SEPp58OAuboubFRajdPi53ykhx3A3wNYCvYjXLAYIW27QCYzRBEMlkqtG+ovMUkOGmSTYEm6nqCDheI2BR1jkCtULAXQr6BGzoHvyzvjbwz+xd18BgUzQachaWHY2ocfVZtxC1oRCuxZTHqmW2pwCApDGDmI2bgqY6oi/IwdYYuq3csTNmLqTVrNLtpMdOS9ZAxtU50FE1TkR8cSdTTXlpyZpi+R1XWkMPU3pO78IfPvxoqZpj6U3JR7imbA2SIFjhbwCXWXlFqbYIBivSAaQ6g7R4C6X38a2VRX2aSVmO3qR5qhalETvOa2Pgby+OzJvu4/db/A4OHqtSxnm1v0rTPVzgAXVSu/p3qmSc8AKh1nF1egC5Hs7Trunr+9PxePD00DflpA3smlWw2ergAFYugqnqRljEnODoY1mPXIuZ77qtS+ppbcL12GTVUujALgb+sST3zJ8BM1VOCanAlSRlNvih+BRqz/g/XKRGllYVInaPMq5pvMJiCBDzJhddFtyniPv/cY7RBaML9J3fdGQ16/spd4FvtYvw2HSRRUapfhBuyUobG4seqNtIcXtWxlkZPbzrcCY5qziAZznf2Hl823lauvOlkmfaD++5i5iMWBWxOmJ51LqzRRTuOLQNr2xIr786OaewK76GhKsrA5trwNCpIelVhE4LubNVPJi3qSjQ53HqyER/g/I2N4tmt9brWggi7b3mrQV2WfKzPIajaNa+kERL4DkBIPzrz67PVyU0bJuPTBjMAWS8VkFFMQpWKyhIutLpo87NHUVUe9tQRLv7x5sDgPt2hvNOH93V6SNTk/oFOvDZ/NTMkV1AZdSBIWPzDEAZty+BxL4EYj3svQSS9iVg3wKfjdqWxwAOQ58Xj4EIk8WMY9axsQePWbFvlSjowaefafeDb4pdBmsA+jR4IIDG38MgnJv+QxCD/wmIFiSz0ta4aLlGP6FgYGr4cXdJmEXB8JnebOdv"
end
end ShrincsGolfCandidate.S2769.Machine.Mid.Clip
-- 2026-12-18, Kasimir. Dispatch all four verifier decoders.
-- Keep PiHiker's WotsDp convention from PR 1008, 95b69c39d6fd.

namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Vf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.WDp.Dual
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
abbrev vfCore : List (BitVec 32) := Survive.unrankCoreVf
def entryVf : List (BitVec 32) := WDp.Dual.entryWith 0xce4fe0ef#32 0xcccfe0ef#32
structure VfAt (image : Image) : Prop where
  divmod_128_64 : CodeAt image 0x10c4#64 CODE_divmod_128_64
  unrank_wots : CodeAt image 0x14b4#64 Survive.unrankCoreVf
  unrank_half : CodeAt image 0x1418#64 Survive.halfCodeVf
  core_head : CodeAt image 0x2e48#64 Survive.vfCoreHead
  core_tail : CodeAt image 0x2e84#64 Survive.vfCoreTail
open ShrincsGolfCandidate.S2769.Machine.WDp (br_pc sub_imm valid8 ofNat_ult ofNat_ne ofNat_add)
proof_archive 595 "lc4xCsMgFADQPaf4Y7JIYgo2gQ5NOrZTwKGb1C+RFCLWeP4udqjg8C/weM7bqAKCRgPHeoUR7vYToJ5skPiCnjcwXqBeDh9tRLaqt5l3jdIw7XcHbcOC2hA6Ubk/6UmVOvGjMmnZrCNj54TxDHtQJd4WJEmWeEGaydIpSX0mTWRJFE43sjQkaai+"
shrincs_block uhAs := symRun {} uhA 0x1000#64 30
shrincs_block uhZs := symRun {} uhZ 0x1000#64 30
shrincs_block uhSkips := symRun {} uhSkip 0x1000#64 30
shrincs_block uhMs := symRun {} uhM 0x1000#64 30
shrincs_block uhVs := symRun {} uhV 0x1000#64 30
shrincs_block uhCs := symRun {} uhC 0x1000#64 30
shrincs_block uhBs := symRun {} uhB 0x1000#64 30
shrincs_block uhDs := symRun {} uhD 0x1000#64 30
proof_archive 627 "hc5Ba8IwGAbge3/FC7skjo1mpu2UWljtZQdhMHDgrdivWIy2xFTx35uIp2Ujp5D3+568GXR3rg3B7KjXdMC4++gwR63U1/bz2NDgEixg9EiYL6BbFQ2e2XhmEzTf+27wmAuDcuWxVdCsPbMOmqVnlkFTeqYMmsoz1T+moRa6v1RgNS7YWvbT64Y/TrsdwY2eId6lTDMp42yaxbMkEalInlLJMbHuBaxrwWIXvI7K2IfsZ44QIHUixPx3X3k1dAJr/u5jdlAUBQR3xfeWPM8xvV/lm7SJrX0szXh0Aw=="
section
variable {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCodeVf) (s : MachineState)
include hc
proof_archive 7075 "7ZjNbupGFMf3eYoTdWM3ruUvwKQJVSBZ0lslEotEkWXwgK0aTD2GQleVurlvcZdtn6D7PkqepGfGfNjYGMw16a1UkIzH9pw5nPmd/xnPNPTmdkQgckkQkjHM3DsrnE1AcKcDuAYq488t9OEK2l7UIwM5GH5vR1A3QDDga1BEEa4vAD9vH3+DSIKniEwpeGN7RICC2gBNhwhv/g7RAVNqQ2TPcWORPCLRIxmBvFBV7ERT7W8gDH5uLyNCQcCzexCS9w0x1dbVnTZzOWcczXyfcdQ6jpMyVP/8gfJH0thI1Q91hUZPC8fNzQ3oe5ytfanOXp1xtvAa/SEklIRz4sCLvKhJ+EydHRoSh5AfNX7k91R+UzNfMbvivHr7+CvYUhzLLmawveY4blxjyi1xMNeeE3BZky7Hj7OJFRI/GLB8p+zggdAJHHIXyXTWB3cACkteob8Ehww8h6DTFFATuNvsMvXGU3h5JHTmR3LQ970Rlbg1Gf+PBB/YFdn2/VcRu5CFPUBvP/1hSeBK0J/Ho1vBcIiCYPHv1ujWyoNM5jaakPiw4dCXcg9Py/FThCqGnZLxxHvotJW4Pybjh59wVGvi+evbb5/+vJhmVPC5jAqidBXLIH5TIih4QxAu07hrooyhTMOkMlhuIQpn3LcJHwL2O6IpIhCfkgJXzf34VcfUM2PqOcMUEqWewNTzUUyFFoZWWDBvDFUxv6qzTFyumgpvshlPDJ88jwk7A0hPP3rTUiyZxSxp+K2+oLJw7VclVa0ODRYPuvrNAmLivysPCLdZhe4kDKWlB/2zvPGYd1BNw6g3DENp6A2lWaupdU5biqZzkNQtg5GmlMQoT5JqSEZajiqQqMYhidK0/CVCbYfbjHcFZbU6frsM3m6GXE05idxueWnTjLS0GcdJ27kKZa8UlWxqBXeOj9qDAaG0Z/uekwKqJoK54ukEgJM8KEla2eymhylHbfMgtcYBarMevAuvPcZrL8urdphXOwfY3i6w61M38B28fuc4IVfOjYLCjHqTEbjz/xrZnVJkG8V6q8Ox78FsDZdXtpUd+VPS8lerqtYr8YtHdQR2GIGdLIEGhqS8YnYqKfSd/S8YX0Kpb5dCr3FQVLFKv4uqstXAvyyr7K++h662GdXtLNWN03S1/Xm6GpKhNyHbBPjOqurVeB2CKQ9JrNd9fo7QsfTC0wIsY2lXzDxpj4PiLPabYJMvOMv9DzTFlZUOe+ayHKmFtWUbVHcqR6E9oRhUvDiwKdv4KZcSN9+22Fg5mf7wf5E5Lh3R0LokY5rFSZUN532pcDYPC6eeEs78sDfxGyUiky+cBkZFZVG5vIV4OyIhlEU77AcUUjf37KjqO9Oio4X1tKQeNHYe3Hh67GSn9jcz5us7PeqHeuiMQqUQoHpid1TnR2O7O6orG65WuZJlC2fHzsSHz0Ry0jQz8wYMrVYL04zPSZl6cc/qxX22XjB4TqgX92eqF5uT43dXh5hxGMsW9o0Lxt9/rdZjyeW93jSVVA3Qtbg5CCaj8C4cgYD9NrkhrJdhu5vrHMzsukyt7azLRLFA2TceFi/2MkbjrnwRGUz8JbxsYhMF/NeKgUjOECusfB4yUyJhQk8+TDfnPLltx7F+IWHwul6RXvwD"
end
open Survive (dpDegree dpSpan dpStart)
proof_archive 20958 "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"
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block vfDJ6 := symRun {} [0x17d0106f#32] 0x14cc#64 4
shrincs_block vfDH0 := symRun {} (Survive.vfCoreHead.take 2) 0x2e48#64 6
shrincs_block vfDHD := symRun {} uwQ 0x2e58#64 20
shrincs_block vfDJ45 := symRun {} [0x11d0106f#32] 0x1568#64 4
shrincs_block vfDT0 := symRun {} (Survive.vfCoreTail.take 2) 0x2e84#64 6
shrincs_block vfDTD := symRun {} ((Survive.vfCoreTail.drop 2).take 5) 0x2e8c#64 12
shrincs_block vfDTRet := symRun {} [0xec8fe06f#32] 0x2ea4#64 4
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwBs := symRun {} uwB 0x1000#64 30
shrincs_block uwCs := symRun {} uwC 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
shrincs_block uwRs := symRun {} uwR 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwBi : allPcIndep uwB = true := rfl
private theorem uwCi : allPcIndep uwC = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
private theorem uwRi : allPcIndep uwR = true := rfl
section
variable {image : Image} {b : Word} (hc : CodeAt image b vfCore) (s : MachineState)
include hc
proof_archive 17707 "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"
end
theorem core_run {image : Image} {b : Word} (hc : CodeAt image b vfCore) (u : Bool) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s .left → Table s (side u) → r < ∑ j ∈ Finset.range fuel, sc u (d + j) → r < 2 ^ 128 → d + fuel = HT0.target u + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (addr .left 11 d) → s.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - d)) →
    let x := find (sc u) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count 54 8 (HT0.len u) (HT0.target u - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    obtain ⟨hl,ht,hp,_,hg,hV⟩ := dims u
    obtain ⟨_,_,_,_,lb,ll,la,_⟩ := layout .left 11 (by decide)
    obtain ⟨_,_,_,_,rb,rl,ra,_⟩ := layout (side u) (HT0.len u) hl.ge
    have he : addr .left 11 d + 8 ≤ 2 ^ 24 ∧ addr .left 11 d % 8 = 0 ∧ addr (side u) (HT0.len u) (HT0.target u - d) + 8 ≤ 2 ^ 24 ∧ addr (side u) (HT0.len u) (HT0.target u - d) % 8 = 0 ∧ 8 ≤ addr (side u) (HT0.len u) (HT0.target u - d) := by
      unfold addr; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run hc s hpc (x := count 54 0 11 d) (y := count 54 8 (HT0.len u) (HT0.target u - d)) hr128
      (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _) (count_lt64 (w := 54) (k := HT0.len u) le_rfl (by omega) 8 _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8]; exact hdp 11 (by decide) d (by change d ≤ 448; omega) (Or.inl rfl))
      (by
        rw [h9]
        have e := hright (HT0.len u) hl.ge (HT0.target u - d) (by omega) (Or.inl hl.symm)
        rw [hp] at e
        exact e) h11 h12
    change t1.pc = if r < sc u d then _ else _ at p1
    by_cases hlt : r < sc u d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc u) fuel (d + 1) (r - sc u d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc u d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := core_run hc u fuel (d + 1) (r - sc u d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩
-- Adapted 2026-12-18 by Kasimir from WotsDpUnrank in PR 1008, 95b69c39d6fd.
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
set_option maxRecDepth 8000
proof_archive 18795 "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"
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual.Vf

namespace ShrincsGolfCandidate.S2769.Machine.Survive.ClipVerify
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open WDp.Dual (entryPC metaBase low high)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev pc : Word := 0x2790#64
def code : List (BitVec 32) := [
  0x010002b7#32, 0xa7028293#32, 0x00550463#32, 0xd19fe06f#32, 0x0010006f#32]
def target (l : Fin 4) := if l.val = 0 then 0x2fa0#64 else VF_PC_unrank_wots
def output (l i : Nat) := if l = 0 then HT0.digits i else unrankWots l i
def verifyV (l : Nat) := if l = 0 then 448 else htV l
def call : BitVec 32 := 0x505000ef#32
shrincs_block init3 := symRun {} (code.take 3) pc 5
shrincs_block jump3 := symRun {} ((code.drop 3).take 1) (pc + 12) 5
shrincs_block jump4 := symRun {} ((code.drop 4).take 1) (pc + 16) 5
proof_archive 5649 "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"
end ShrincsGolfCandidate.S2769.Machine.Survive.ClipVerify
-- 2026-12-18, Kasimir. Embed the paired decoder in the shared HT0 layout.
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open Survive (DataAt halfCode)
open WDp.Dual (tables metaBase split_loaded entryPC)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
-- Eleven-bit route words adapted from Img and PathSlots in PR 1008,
-- 95b69c39d6fd (ty-perbole, Sikloon-btc, PiHiker and matejbester).
proof_archive 3566 "tVbNbtw2EL7vUxDIZRcWBIqUtJSLHOIfFClcpECQ5mAYC4qiLGHXkiDRXgeG732LHNu8lp+kQ+qPsr1CjbYwkNWQw2+++TgzTCJTVHGVnZa1RMfoIm8UWp7k6ncpECUrdPweXS4QwvcYxzJYe/QdJQ6Y6zSVazmYmKZRGowmDqMkiEaTBpFtxj4OYmO22DQN/NDaD3wW0t7kBIwQj7uMMGI5ayh7F0xmYXuwz6x9TgNKR9OjE2bAumPWEqWh7cxpQm3e2GPwZ50Gc3T3MJXUApM0mpqJZTKsRRuxfSxDFlruScQi2wy90GImJqGooNQiAiab8AZmbOqOxzR9T4Cm9ulgbZkcWGIymuuI+sTCjkVEmbXPIypGk+AIR5ZiGPuSrkczZTjU5tUi6SrzN540s5UJbCSWk8o8bGLmzTmD6r1psD2MJ6fJ3OlwPXH2wunZ59g0YfY+TZ+FCuaICj519qfYmIZzIuAhjVHn8+I6L6SWdVD96GiYDcZtlytZ812jnT7f1nf5nXT3ZZ00F+fokqx9tl77IYlI4HhQE1A18EsYw6AExk6kS7yLV5Y7DZJwxU++KWlCKR7v2q8hDnwvT3d55YqyaBQvlFnSpeDWstrlgiuJIuajJX7HViuDLWYm2dVCZRL2b3SIzU4W4NgHc8G8Vhl6D97aOf6G6j267LedZwlvWvern1Cd7gZYHbzD1Z8jJkZPf/yJfga+7umns/ONyKTYbrKb5nr08Yl2gvtD6EtRcbGFtBMLg/S8EinyRKKjrawLuVtUdX6nhehJaHU3/PYeLTmKkejF0EKvDPoy47DILWTssxUsx7Ac20JENNTrGkPY6yBni8T1hcT6H/HW21pZgCHUSJscwGrZzal2f8OrShaJ858sDUSckam+MCfjThY7mRhLxMjY3qX+fMkWqA5Sb8xfrGvZnPl6Vrlnt7w/1bjE9fqiW7y4Md0Hm4rXoNiDHna/cpFBM35W4PT4f15jhwPrZ0Dhg/p3F4ristye8Eaipi+QDpZbW6YTuvUY3UgYAS/WBUypNCVByLp1Q+Oi5IlMUDNUSsbvJCrbqdVURt7WBdKAJSsXSD/WS2/LJ2v16UbBP6u2oZBWPUG1L2cJ9tyAJOQCdTIT0KBb0FktD2bf40IAoGDhZtwgdJ+IqxbncOu1UY3jvuxji1tlFH0l9FTknsfhua1V1qmTgeK0O69gWHhvmgzDLWjSwBQOy3suFHr6/pdJ1vWc9pc4WhzSzoMuCzjw9P3HYtKeDdCWr/en1T/mZTvYBuN793o7dE/gs55oXw2tBbjMtUMZK54XOkXuxI5wEkiif2a78fKWOWXKf1BNQ8IPdOZwSZ0fvIHti7RyBPJmdo0UApFZAHp4F9IxOQ0XU/Niu9nlxRY95Df8Wr/7H/XvI3qIUaXH3Vd4rcHaw+fwfwGwyzQdV4j3OM7BU3hyQeYWLrYfYj1By+q5C0S53F/1gzSBbSALDh/huupbofKyQHsYtk15I9HSjfW1Lt1fPlwg9x4j4LFa9Yc1fYA7Qk1+XZzfK6hj4mkXZHr4uCdzoRMeopt3CC5m74CnAwydLHH6RpcgXnuDmdbtbw=="
end ShrincsGolfCandidate.S2769.Machine.Mid.Pack
-- 2026-12-18, Kasimir. Dispatch from the head and leaf decoder to
-- the paired unpacker. Adapted from CodeWDigB, Dig and SignerDecoder in
-- PR 1008, 95b69c39d6fd (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.CodeW.Dig.M.PairedPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
set_option maxRecDepth 8000
open ShrincsGolfCandidate.S2769.Machine.Mid (saved_position same_owner same_leaf item index paired_ranks edge_ranks DigMem)
open CodeW.Paired (allowed)
set_option maxHeartbeats 1600000
proof_archive 2055 "nVVNb9NAEL3nV4zExYbKcqAJoaFIaRJ6oF9qpHJAyFq8a++qjjdabz5QVYkT4swf6BX+Vn4Js7YTO4ndtJycjOfN7Hv7ZpxoNfX1VDEYkRmjYCVwBOfE5yJmI000s8EKMXQqJYVJ28W/gi4wcEE0LH/+Nk8b/14pOYE5Z4o1ACbSVEmckOlzNgZ30XSZ+6J9CMdwIvQN8x0ZGDxGQgeTnZhohEWMBIhb/voBEbyHw4OihLWNs9KiHXgFHXgJkW1X1Lay4qZsT2MOtpDz2N06WrNZczSEYzpT4Brk9EyGO8jOY6QMImM1Y0nOSyGvZmsfsUPXzYmpOmI+T3lhQsaKqWe26OxtkZFPG8ylokX9I/go4if0aBU0nBmpuSPjpux1Q3MmFRZLjBM9GcDdthnv4Y5gKCsCr1ttDHATIVEk52hfco+nBbA4xjJDJ7B8+EPDK7QkOaBhn0vhMyDLh7/YO6ZsgQ+NTQlwYtvGygMRGkpJ+cWmtY/h23dQc/iSnRRjQgsZf+0CWxBfAzf3vzJ0BDzKIOnRKmBFnMs59AaDa+/qcoTS7YhV+L1Kyq2RWHWsqr2LzoYUAiXHoILoYCPBI9RcCP5Cjr6MQwXNLsgxC0l2ehFrpvASPZ8kaHYc3+6HtRipDB5YKBplvqCsmMSSkmPmpY4rqWhy1qO3X/TNgVPA1bbuaw3Ohr2bYY3EZiRq5C0PZp28eelKhQ1+r8IlPxhRUvWMCVNGJbolnsUOeJT15eeL4fV/sO7sZ52XrmbdeT7rCius6K33UT3Rk9ORd/2plmi6bmrIbi+tOsJ5i0rCradf84pfzqgxUWKGiw4HBXf7bX+qcQtBnH1vbcPXUiS+TfqSMoeab66wHU1uGcQbUBr00uT+5WDo4dBhusfHSegFgkU0yaBv3+XYN41/"
shrincs_block dfJump := symRun {} dfA 0x1000#64 3
private theorem dfInd : allPcIndep dfA = true := rfl
shrincs_block dfLast := symRun {} (rkCut 0 7) 0x1000#64 7
proof_archive 11063 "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"
shrincs_block dfJumpVf := symRun {} dfA_vf 0x1000#64 3
proof_archive 11307 "xVpbj9vGFX73rxigCELuKgpJSbvr2GvDddLYhV0HNhwXMDYEVxyK9PKiHVK72lyAAgWC9K3oH0gfCjQF+t73/BT/kn5nLryJ0q7TGkk80ohz5syZcz+HuxTJRVBxVsW8EDxjYfQ4D7+M2CcsSNMv5vjBl3j4wL+I2DGrxIqzT46ZiNJbzQ4/S0Ja/ybJggXW2WP6/o59s8T8VSHC75gVzzF/WIT8QcUU2JI9fPbpZ37I53jqx1m58KOEp2EJVPYthv+sWPQ3WUu2z5y1OwnnvzmY2swSQX5WEsi4Cs44O7TxrMSup8E8TnL+osLlDLYl0VCO8XXMCM9vk+pLPh8X0R+Cih1MmTVle+zQIxSvAImnmMU0fcXuMo99BSCDyz2QuBa8es4XbLzG72MibHroKMJid9aDmAGif+Qrm30iMb794c+sGrEXFV+W+q4lcx0GvBUW/8mqhu76/lvvYNMWiZcxnF5+IXjJxQUP2evx+mA0Xh9ieEcnOMNgr+k8xCnebEboGyRy/SmkXV8RUK3LHTRYDFS0CeUdbUE5Myg3rvOKfcy8r7wDfM28gxn7gGhrXw8YPjt/tqrKJOTstaXoG8mvI3vELEWKfBCZBzMFMQOEYgFU+vQKCOPgAnx36Xd5lT1f5b7gaTGHjv9+lS1hFsY8LKWV43J1yqDahx6bMOv0ikGbQQc0qGSkbpbEyliZZEtW5OkVe/2cl6u0GhenabIoRzXmMSQ0Ys/o6RiWZ6ZxAYMYsQdhKMb8IsDzz/Q3NPDkjjkPhyx4zkWQJl9zFp/jBh3M0B25DWTtKxvapvvsI5KH4ygtPmZABYA9w5slYbY6qMtqXBXSzoD93LWH9BT8BFFj8DQbVzDZEpy5ULz1iygCtC//JxZKXr3u8kVd+sS2DR2C6OhpNolyN2lEx4urTD4BQHs3PBpgfIM/I/zDqsU2dIttKBdradf1JGklETyCx2oIzNrHgzYWrXJ2dsFijIzFGTu+x+77cqukOZZ6i+fg45MEBwGBPy/y0i95GrHx2G7BettgC7hzvgOH3VNoaAcOjr2+nncF2MGlf+ZFRUf5eQJ1LoQfBWnJTyTCswvFkXlQ8lJe+DKpYimkb+Xn3Tv32odtsQ8JlgY593NuJHvpTq9X4eucXSM0xU0ZE3kQQqUXrIdaolQRQqIC+XeYuGSvQeHI2GEQhv7XXBTq+ncYXwdzTAzRxTsSPex7fyHVrnfUp3uTzJb72UUlaFp3HMrCldy0hD6s7US1q8B5DfSsBT0bhp7VjrwacORPAjxWX3DlXUcumMMOu358reL90jV+qycw5tvSrdm1r9/t7encd/b1i12+Xrp6g7Z29Gvj6HcnC3vOpsfvyCermJXpNI6yGkwz9vYvf2+itq00s6agJfE1O6/VMiPRNz9abg8qVfs8vdNXcCNGPhDX8fk5Oaacn8gtSV6B88oVbvqdhsW/zOtAFcpqCPUWyUiwnsGKajM+dTOv9S6mXROo1jJQ6Xjx9sef/BGSFq2gJbLI+Hx7qPUHQm3DsTrQjpRsDFbcp2UW7fmIKELkg6L4Q/YIf7tjtaDV+z6Ntz/+C2f+/B/FQN5zTi1OEYeUs/BmB9oz1Zq00M6Jt0Mq16fpaDmPgxz5tbg4mAJ7toI/oWmYXGC67mTs9+7dY96BLXNPqes6Mz5mfuvIGfgfCz/HuchU41cjViP0lbH5KnslDhQZXwT2Nna2takmsEbi3wCDYqIyEUoT2owgOWRgg2G/hTyHYFRQF2qTYaciosEMjf7535bVpOvaK0Bzibq72iUgN/9J5z9wFP9g2zboTIKKqayfldfaCaC6zpSF4iPUib8zZaIvkBG9h6rz7BeUnWrvRunZLzs1XIBHyhuTEhNUoEru4hI2TsKNixX5kEf4ekDRONA70yQn8l7EkNa8/LxIo4dBHiYheYoX3uHB7bE+f/w0Cccv82UwPxs/oU1DV9leQZobxYHXq2O9oTotqSCiALaL/L8ox2k0GcORyItNevsnN9rvqf2t6pidsfnVfIQvUqvJVNan9Ej9nqkatFtByy26xn3OK1nspTyIHqbFKQuTBS+r59IZEMCnyYKCU9WmplsaxvOZs6lR1haVUroxc+zBzKtbQTqA61kxeZeAvS7j4nJ7u8KxZbEViSLr55JsOTIJCaGwtiv+OBTFEqgMwUB5zZXUgY1r2D/jIuepiqO3lF8scdXQhzSTKilytQRlgkIAoDitgiSn4PXRiKl/kUAIIM6E5jQWGManjly49NMKcnHqx277sVuL6Y8QEon5eXCJ56p3cyRhwbtxVoS0we/xW21dyXRm8UVBJjdePSkWUr10zt9OBwAi10eMZmVMQUBaMHK1cpkmlZ9EpSxBpMOuT3jZOeGlRD+DVZEKOiC2vYZDwaKU+9pfE/nLAvflPn2JZBF3I3O86kVnzFd5hNRSUvnyDlMCuUiqKxVxFVHP6KjiEnklsaZNQvxy7NKHR08fxkUy58oZ6Y1kEHJjZ1cblpFChSQJh7o5kIV3mxo5mPQ43bMT8urhQgmx3riJap+sYY9wtUHlMwWhDbCWQ50CbCD/gLYNktaO+Hwk9YgMLVulPukTlceQSlS1A7hRNhpIX8OLkJSOBIcpCRAHQWANLyl8vP3hT0xADSgzuoavlsDdXfIA1jWQQvNCFKs8fMJoX2Mf6vb0Gx4Eax90QG38JvUEC6kBIahMOr7Xzt7l2ShukoisvZWijNjb7/8qEftUkwTNEu4p7zgDjKJyTGBDSGBNKiNpXEblIgpgzDFimsQ0KzGWGAIjw1ggLVtMaEKslFkaskPjY2I/jVx/KbRTV/06uHzE285ZayDGWGIIjAzjkTdiHLU7944abGWFLKXBV7nUKwuIADpfVq4LWcgiplL9OpgOwzfaO5c9u8sIUFKCa0uP0nBQh3HmEHM+BHnUX+DuIT4mjiYUWWBSxr6KfNSzR+hZ43IsMJSth49ezOxdqxCkRpBtAbEo12wST+KzD0OWaY7X2dB0+UqpdeXalDZRXV55u8orlyauKrTo4zY+Js4JyaSSGIXBKKIdWbSqf73BRqDDZa7qeo49krmro3JX17Fb55C96E6d4k4W4belzYisCGtiawcutg33TKYM5g7tB9lkhzWaMskXKa+KnDz3iWnTbOnn9TRqAo3CWGIIjMcY2URrj7TktCiWWnOs2ofYFHN9CiPkxKDvjixUwYal6gwCtdRHS0TD+kEGpe/RB5GWNqJQc6IVmjjg0/2h2SbJoWdvWPyGHgen5UqE9KPtjK6DoFsCYZcfcB0lxhJDYMQ4XZa0snI9o49sarxA/SYMvKEqopqAj3DE5GThppGtPJ6QeiplMLed9G8L7e49gX2d1Cr5dLpVJZnRSdWbdrqd6GraU8puUvrrt4+JHdmUUd9nIj89+YkaVbVydX1KEajXAH7HTo+Qx6FMNh1msbvB3E7i1D7qgwpK9AzMnR7ANsTXoVf8hVecNtUf5oERXcLihERnQQ2UloArcIFB6qsjE4mu732ln6W9PXOn1gXGEkNgXGJkM63P71ZjzpH7MlmdgtzlVMfSaVfXpxu6fhPth/JT8JkOew5lU82rIWe6ERzqks8YAcVYEwMQfebGuxHQ1s6KORA0W8oDKR88DDTdAdTQOttJq+x240IG5+wGOFGA6CwyVz0Z6Qaqmem9Wv06MrfbrdmhZa16OYvzXuqXkb6QD6QwEf2/rVTup2NOL1QLzJedI3IyadVOEW9ulu/Nbq9Fr9KJJDTCGWnZyPoPxvj934zAkEW0f06bntpU99RyWSya9UiBXyfianIzGZM7ZvFkUNK/voTfr3zgW5V4zDsPXLrT33Rb/U0lOrPeFQG97qimnfcdOvASX7MZZt1qakcGJ07ab9oa530Ouz53aZgMhIcL7svepOxedV4SkKv35b/7eliW1bw28IzjKif1bFrPsBcoNJUyWDg9b3xCz2ajTnohm/qd3r5hdneqO81gfiZRNk0y3RpuZzLtNxdNA+/EvtPLKrRkmxCIgGl63cFyCSjVoCqiDpss8p8qnRpy64886k+qa6YsTtU1NT/1Vtc92rJVtYvagqd9w78N/27Vmkvo/Q2jUMwDcgockqYOUxuitt0H5btTM0mLmOp2yrdl7W23SGhqeailPP/0SicesSzqj5H9G3PTb9J0gm7eQZCcmzfrw6+ManoouB+YH3AqC/FALMCF+379/kD2GqnDaToYLr2fObytepTy7ZRc1g0NuerViycDEYK89Marlo1pbZWgUfJetBYbln1eFOFYtkjekV9GgJpd0TZ2FQ27iFve0f92FZA6cJPG6wgUQaZTK9rNtB3xR5fIbJ8d7QnbHnwBkId83em8C7v9RyCWkiH9lZ30wJJzcmZ50g8LGRNV58xuQKasufBGyMB1YmofeXSfb+s3Xx2XpEjfwnvLyqZb+x2TwRUtXSTFZ86GYvc5Z7NzR/19gXkhs0nb0Xuhzf3wJsS5G8QhaqHIln+k8ZFnf+xplMqlYwGLd+tuuu5Mv2nbYDvCBc4ocLWuLYNEwF030U3W8htbTp3RqdlyOWNvupo8qFDevrf3ptaYify1SZxWH/4t13i0hfGRRKTUZP9oz5LobPXnoMgX9t0DhU9iGQVObWynzjWYJgOY9o9auNwGlzusHVudLCQ8vZGEp1rEt/4L"
end ShrincsGolfCandidate.CodeW.Dig.M.PairedPick
namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.CodeW.Dig.M (ranksCode)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
proof_archive 3569 "pVdLb5tAEL7nV6zUi904CAh2nPQhtU4fkfqI1NY5RBZaw2Ko1yyBJbFV9dpz/0Gv7d/KL+nMerEhfgQnN8zuzHyPnVksQyZSNiGJENzNQpoyn5yQcxrBw2mUjQ1cIC/Ix8g3zqmnf5+8IMPZHiEhvWaEVgN8KunrmWSZjlr+hqg04EXYsBom6ZCrmIvTxDjNKS/eLKLSG3J5B1irAqtFW8MBbHz+7KUKkZqbx6PEpRLq9eCpz9IomBlncSYp50D3Wr04m9ARIzchSxmkGFHJFiw1YHYFGRoh4wlLL0TqZ4afioRYpt0ErGNG2oC+VMETvs5BfOZF8GN/zNKYcZUS2dz++g1ZB+p3Fk0SSkTMZ+QyC8UNaZhTux10n3QcKIv1mmSfvI5kn3mGCD4BH1hpOOSpQlAtnXgkSMVkWXpA8iyKR6oSIT1A9koaWT4knnp056wyTAU0GhCH+EpcXc7ikQwHz3TCJtoYjUAupHgjZAZZ+m/RJpHLKJ4b90MV9KPrifBdy+66SGah6jrS/bfuec+tRhyQjgkyIH/1AFzNqWV6Dj5v40mWwIxKSrWexymNxy5ueRyoi89fv7jlbAqfM9wJXym+jC6kPHgcOnN6eLxUzbG6D0CFKNSqBw0Fh4X6FdeNxevlJkkjvmaTev0TtgVRmsn1LcamstxfbUv316FVHg/9wGCxTGf94JFN5jtOnSYDGEpCO6DmfRKuNhhwwhTIoeiuguZqay0G1zwWLQB4OOt0f7+SlalVGccbxlTb1Co6lh7MOhdm720ZVXkcCO5Xq+/dlfYR0wuAAaD5IVaHjQsxzpMt+m4eX20T6dUaX3c09kLmjd9PshHeEupVReE5PLXJDXEXyvEOLgmj9/n0TWnBvQ7W2aGHYsmPbqfww9Z+bE236ss9BmhBi2G8QXxAsRC/xG4X7Rcluh3kUohfZlzrhMMQLlWoqF+MOIbb57oEEeN+psabdeh7atY1VBqMnyt71KzVGU5xfx+BFHdTPFD9+sffsZcObCf4oI4AR452awjVg9/zSaL9wKP5LU7wI+tDBINoZ2M2MT9q1vTnWPuDg+vSnLKOFQRmJ3hyaA822aPyhbi6RZpjYtX91FHz+qpFdjX3uLa5G0VasR1WwwXFfP28QoSWyluyb/lBWr5xbRQ940JiREn24r6wi/m0kmX7jWtv+66dY7tHPVNfuHr3bhduwYiYyKCwucJzndFsSj1Jbv/8rZyz1hLgWSyJDefmwLE6zRYJW/hXo6VgQI2NX2cP7pB9yDmK30wli32sux5IDaXgrNz++bf3Hw=="
end ShrincsGolfCandidate.S2769.Machine.Survive
