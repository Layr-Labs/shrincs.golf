-- Modified 2026-12-18 by Kasimir. Cover the paired owner caps within the same total replay charge.
-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.RedPkJBill
import ShrincsGolfCandidate.Match.RedPkFReset
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open PkF.Transport (fold_first fold_run)
noncomputable section
open PkF (Tip)
open PkF.Menu (ctx below_ctx)
abbrev O (p : PosN) := OwnerN p.val 0
abbrev Qtr := Fin 2 × Fin 2
abbrev Oct := Qtr × Fin 2
abbrev Wire (p : PosN) := (O p × Fin 2 × Fin 4 × X) ⊕
  (O p × Qtr × Fin 6 × X) ⊕ (O p × Fin 2 × Pair) ⊕ (O p × Oct × Fin 8 × X) ⊕
  (O p × Qtr × Pair) ⊕ (O p × Oct × Digit)
variable {p : PosN}
proof_archive 9472 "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"
variable {v : CircuitVals} {z : Wire p → Raw} {h : Hash}
proof_archive 3560 "rVdNj+NEEL3Pr6jLSN2M5U3CIJaBgHaWj0Vawa5GwGE1stp2J27iuE3bSZw5cUIcuXHcK/wC7vBP5pdQ5fZnnMwkC5nIdrpdr151vdf25JHURi4h1iKUoSeBRSO4gvtffwblQARso4zMYA0pKA5TuKMT03jLt5DilQ8LiPHXlyqBCYerM8DPUizkF3irBjs9BanmUR49yxGRoNjkPfvV7lrEFz4d+cXCnuLyBFdT8LcIF8scFP16NAZvjsRaQiSRkMKsT6t7mSyAMd9ZcCfmnIYsOmRqmYJO4i28UY4sHFXcfgx6KeeiwaJS1ZOniKYPBA5CFhRyTiHvllikKU68Mjp0ZZHjwN9/wWyV4DVkUJQrHEQimUtcYuaqxAyOMbbIaRI7mVNw+sC0DAbq683kw48+cH/A7rrU4ut59tVKmBDSkuUIGBbNYYLnczyz0UVm28ISHUpAvBLKbOBNpJ1o4dxJoz0Rhs79L79BNMJyzCzucU+OYd4cu/wTXtEn4izICxIRd0W2QKIKkqr59OlMx2ua5e543+Ck5W8JO8yXsd54O+gMm1VRHsEnkOrsu5d6blfp4v2qZ9yps+9gxGsnkrc2E65G3jfbT+9itsZqLMDr19izXJrnWiVZ7b5q7GWZpGe4Pc4BRmZ93Zg1OGS8YezAbpe13RSqnnp3UPEHfXZ5us8o5MSMRs5UIuH+7R+feQ5+a6sBa7ZBbIxdkBHfNzrm92//PNaZ1o2lmK0TT/ThJYcx+fDy//GhON6HHebisAfH2P0RCDSaONJX466vxg/46gH3RKe7p/UOSfaFiGc94+w6pit565MXlU9k65JWvTsRTyY7Wu6L1x9GnFOEvydiV6/N/lHpcQTDsTF4R0m0bLFvhXmSLgfl8j2j55Ueys3xEe36/127VTFi92HX1+tk0NzT1DvpqndyWL1D6Wa5Dhan6naLV9ciWdQyvSlBrEqtvpiRaSwCiQNbWhW9SaQBzVuVUkUi98oJoiULEeQkqMZMpWxISNAfqnQkfN/INVyvkjCWBHuTGymW8M/vJbezUM4gxecOsBTpvtLZN8i8IOZlBDKBz43YACNFUVkIwQp3jC8/uSEuKRS0/ISDlpQPIJUL0gPjzSzCYnVsi8DtmiAwbAm8bgMR9eosj0OXdeGOUEUgIGypUVubrXl6YKfpja+sx6vTe+DZqiq9sDUiPlcmWKn8exHj5nN4xbo1dZKzEjnsCIfjgbmzPCsFU/Elf9UVq+RHGeRq/Uh+3CBXCd6nE/frNqJivq7aVgpKJbnRtBD4+G/2NJoNdDI3z8y8psHtDZ2HsYVzOk24BYH/GTQwKeEgY1o7/Gsn8n4C3BNQ7c0yTT+Ftud32PN2IbD5h2hYBrVavHyjAmn50Jt3VXpfS6yvWVRCx387eRskcmCdpIp3orTNZB3ZvokMy+z7B6u9c8dYFnU8yl1ETLJmJ/BaiqR8fvYv"
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
proof_archive 1325 "pVNNj9MwEL33V8zRliJLu8dKRdpdsTfYiiKukZM4G3fTONjORytuSIgzF457BH4Bd/gn/SXMOOknlThwaccznnlvnl8ylYMrmjwvFbAWpnCnbdpo/06WjgOrMTM37jXH/5fvG92KubIruG2qDBumswmMaZPf6qVKvW4VxLB9/q6r3bGFOrrXlfZK7JOxzvPYNXY8ilUN7KSDb59/THyhjFWrHcG4NDID1hGnUlb+hB/rMRx4cWQFwAqHmV5cwQw64SwwkXuHk/GuwcoDhjANV7efP0IRwfzpXrxSVSPeqNqarEmVgw5qKPDCN1h4kz5h3IkWtcG0oQAY28m3L/RcXCNGVykLBuGmM0jWCGQSL3VF4rhog/tRocd85jTub6pyDdJD4TDlmsR5oEj1MvXUE0f2QIt12hK7EZIHnkz13tLtGja4ZK57lUHMo7CjC/RZaboLzUO0EwgvHOsVHY/lYIC4T2SSWNXCTVneGV052uWBNl6UBul++gKUnmRor2QwC6PnWNi0eCsThNjgadd8ZrRjd7EDrShvKtAwewEbvB9pzsN4YsbU2B6Q/zLq6I4RHH5/PUK+mB6xCdAT4Er6tMCw074Ian6AgRQVERy1H7ckv/X4/GgzcbW7WngoB+ZUZuN5eBjCWI5jllQ9G4Q5zsP/Nd9/ELhzrKv2v/YO5IJ4RGG/CRduvVphJ5WQBsfPp99bWNY1unSONhToCkz8+kkbYAw+DEylQ2udKFUECW1ejue9cIO1U1M92hv7OEzN0fbswCMOgMPvJY1PGCwDwNnUsJ08uApx5ShnACJ9/w0VXmHyBw=="
open Realization (Bounds Base input pool)
variable {adv : Adversary Sizes69} {Q : ℕ} (b : Bounds adv Q)
proof_archive 2547 "rVZNa+RGEL37V9QtEgiBB5Kwhg3Y6xhyyMYfITmKltQz6rFGPelujWbGMQQSFp8Xlj3uIYck+zdyz4+YX5JXLWksDTZJID4MrVZ9vHqvquRcTikrRDWTp2VJgaQTeqVMViv3nSgt7d68pUttX/vDlz/UahVfSrOgs7rKSxlSsIbDpdZwPRNWUhqGdHJE+Btd0slLXJbSUYMjrePj+Li72PCFyBznbuIVkiJqE1sTreNJCKMguINXo1xB1rDxJj6m+4hjTMJow0aukNrIRVdIoqrV/1nJIz0pBdO6ohUt6eUXnAKnMLabxQL+QzNJ65BQJ8NNN4gi11xipquZOTWzNoxAwhuTFd+KlP58T/B8pVVlfWjU7Eka1i2GdQv8hB5egMh9yd6nJ7F96IgMj3IoPTV6ceOMFAuL5AMWgoPKm0IaifBOXwApkg+rs0U9nZb8GmmfeD8iqTMeUOWFn7aY957+aRjaqFnxtM0/he+7odQif1LWYOnv7GscNY7fwLfTevfwMxURXd5exF/Lqo6v5dLovM6k7fRYUgGj37wx0Y3T2S1uHnmHgeYDJBySnaIh4gngltqxSdiNRAc/8Vj7DEHqe5J6AXGYMEQzLUkfiTQ1ckVfVbn0/fXXr7SM6HtlJC29yLNSpwxgNZ4AZOycdm8+0lUtzeZAZsXhGgSyoFMBioonXuT5J/tGZmEqZzTtPvy+jNTuwx98MtGcT4X0FoVYSeL5g0TkW3eprXJKs2yK5r2drVPryIx9FHzmvt3zHEgsRJ/DrXPJoKGl9gw6fL2NyiU77B5+wuZgaUtROWir+orDqCel3TBIsnt4oDQ+3zeLrHQ9KzBMOdN2mq+ksQIM3aittJ+9QLQr3O9+eTfslBRXZxpiWWK/q6jFku7ZykphrcpEibNOnVAVs5UyVzC5lqJUW8HExOkgzMj4PCo685vJ5y8+RUfmsVwr62ySaaBsx2Hdl82bpFUZ03HXVb3umxONdB/u1xGi36Xthjn3kONzlPWRkDLnZw7c0HJBRjR+2NIYL/qbMHZGYF1dYGdJF7OY0iV1hWoSnu/7yPPUBlHs31ku5KIz8zNOCQUgvokUSB6YWFXN8IGAmZXllJIwBA9ecFsII/NBO7+FCpo5/pFrSqJYVeDlmV8E8qEY0RSkSO+X8KMztfQZhONVTMGWe6Hby6OGYnrkGgSARp4UL8Itx9jCLD6ObjHhPD5+6yr+tB7EEiP81+Bz8L5dDhxzzjGNXJYikzQ/zDTvMvnLki8FM8DXJUoM4THZt7hwyb9FMqrUy9gz4iNsSYR+UIXfGdzo/GXjHRJ0rCQ95ieZOcCrerwtZz1gzpUIdwj4hDoQQQdqy9/a7X7oEBsgaD7+7HpwHaikl+45QsfEeRzPUJc9JWNr+0hVBnzdU/ZfYLpGHTI4UlyNFOdl3P1LsH+ZjV62Zf0N"
variable {b} (hb : wide b) (w : Plant)
proof_archive 2745 "lVbNjuM2DL7PU/AoA4aB5DjTbLHdH2AP7Q52il6KwJBtORYiW46txEnQW4Fizn2BPbZ9gt77KHmSJSXZsTMZzBQBAosmRfL7PlHORA6yamUmgEm4hU9VJvYBPiTRe7hdwOnr3yulE66gi3ZctSDDIoEO5OnrPzcZBhu+xtAdRryTTbqV5hf0CoAd0fJWqXcad8el8Vue/vgTvvAOLRtnwVyLG4CSm7SAWqZrYD7hLoAN5YROmgJdfoNWlwIkLN6AzKEteCMyXJpCVMANZYIjroVqBRjY2JBKV4ICaE3lruROvFycx6E3uBLzbfVMcoPYOQwdNoGr4VzTDbrpRpQWrbjH+0WIxoRgAeDA9kQcr6RdWC94DTyXoch1csDwgiNAhcDMEzJc0uAyzPKz6Im5dfkZRcZiA3EQlXUDTa7Q3nTwK9UfFmI5xcN0Mn0NKU8gYLlUCptillVbEqISUPAUKEQGW+5bRCLF3gkk5a1ooXiu2wv99WJqZVmDrtSh72g5lact1AJJOG4w+QQ1KuRhm5hDLSIqhE0BgyKI2kNZ2l3abdK6Us8IxsNu4cWSm5ggCQmPpYuvlTTw3d0by0IPO73/f7BbpJ/D26tuZH49M0TNcaCGWqRQ2wZ10IhcIugfNpFpeNXC97HbO+YGjpQ41dWqgdldz6r0u1Dil+CZgkPjoeYZsD1CcK819vsDygOSILg0OKUrYZyq9tEsmtvfzJu73kwGxrrQuczC3nUWjoHYR3Mw4XmbeRBaAMk+gtC6Idw9jVitZ/EWPm6r1EhdRZ+qnVZbY+cctVMk58MtK9No2FPrZwmjUzg6h4jTSB5FsrTAiH1a8GolaCvGzolx98joe9GUniCWN7p8MI3gZUvQOSlbbBU/XAd3ATVZEmBDGqp6PzSqNM/aq7Gstrb2J3zU+PgZ6l6yp8ffoQjhfv0x+lFU2+iLqBudbVM88MzWgpjug6gDPHHo/JdX8YPROAmKqY+jCRGzA4FZXlqlDZmCM75E/YFWoz4s3G6q0htqhTp11MAhoC1uRuNigt/YDwVl0R9jZNGNeV2rg/u32Uj/YolDH2huiT1P6WlQDSIYy2d07g771RLYpKngtQXFQ+KWkI0FavC6Dp7ed/7ammqKCJnTnPWEPTlvvdGezYefGyGi3OCXy/CSdRHulb0lF3bxeYOKXQnzHpjPTVSPrkedGI5W/CyqQ4XfQPRCjq9N4h5PQmriRqCCaMLSh8Oa7g0rmzpc+4nJ7HskopONaF35XmjBeMVs+TWJnTckOZZsq0wJ79M2duM6wNLn55HJ7GTEsUBlqWCYn+iRjU7/veKV8XDQTEwOsb8US2TDgzMq5tz56fER70+l2s/5pNqhqr7uYHjC/f/718pT5nGtKcnyzgt0sEycKrG6cHKWm28="
open S2795.Budgets (extend)
open Realization (Inputs Safe Kept)
proof_archive 2175 "jVW9btswEN7zFDeSgCA0GVO4QNsM6daiYxEIlEWJRKh/2pY0dSo89wUytgW6d++j+El6pKi/WEkqwTDvdLyf744fteB5xVPQLFQcSAPX8DHPFZB3rOYQUgpEou5DFvGGwvUF4ENkVuw0hND4l9S/BZKoPGTKiPjumapBUthY+cq+l2ZPLSMOIuzNjMX1BsIWPW4FyxIMLmMQGGvFG5yORwj9G9CCZwu/p4efgSdOD7+AK0z4lYkboE/esK2GSMZBkddAMGwAAb3QrtwtV+rFaokwQi1YxSObr61ecQ3M5F4o1tp6RnVp1C595h9c8j1mRq44i95qIH6sUY/gQUn9hOsb8/kWBUye6fe5NDVeYdkDQsZ5ayTeOLBcXMH2HLj5Uut8ex/wTFctkIJFxqKlNnp1gC8FlhlIo73DEMCdmt8NTkSCtbrg036bxWbqeLvseLvo+JBt77qfKIxnNbVMC8gz1WIqLPKYDmKplJfIPfdck4S8c1mJxK5iNfYrrvIOO7/WsWe7MnZhM5+n0/EHfinScUYvnapih9ncWq11YxzpYg6EHX1U9fsOPtuPIXA5aCs9anE5eTsdv4ICXXnWqq5wJIS2GjpuWGoHbPteIQrGRfsYDW/CYdax1y7q7DFmnTFDYNPPGgczrdF4avzKnhmW3SqW3QqW3QqWS6dLXLs1XLtVXLtzXOfP8xh3qxhbN/EuQ7LYvDHcgjPorf16G2uFItLP2Bp7GAWQxUml66dQ8JGpcDnMel0g4ayTExIMfNrxqqU9qYjMTYL0Bt4h4wGgIwNhvSWcvn2Hv7/P6GxujxR0NuO3Pav9Bw2Z0m0yEf4jWXsQmfhDcNcize75nDdapJh2RugR2i/liVYksluOGhFZcZfFuYqsx55jCiW1Xf39AxXPWMoDidUL6WL3UCPdZDyx4EkghBTSEGeJ14OPHCUkzl/FMuSjiNLRG3LR7KJasmHp7pweBdO30YI8db7otPXc3VTxo6uxXF6EL2GJA1w+uhwdEk84fHbzOcbD6OJB6AGaYbU27s007o1ft2l68Q8="
open S2795.Wire (queryTag wireHMsg queryTag_wireHMsg)
open S2769.SaltCore (hMsgFrameM queryTag_of_hMsgFrameM)
proof_archive 731 "jVLBattAEL37K95xBUI0gRIScAPNIekhYJLSSylmVhprF8mSvLuSZei/+Np+Qe/9lHxJR1IMwdQmt5k3b9/szJtguHa8RqAcqsMN7qxLWxu+UekjKCvIlyrjPpJg07LbfR2IeVlrKtHBRpjjA27m0LsZUOtAtsLL/lcT25f976FgBXcpefaw2NpghnId69jH/UD5OeXFUa5jOlMtjqqVZNLn7x9wT2nAorhPZKRl3pLLoAyVq/sxrKHh0UdnyJsDszjJrOqMoRqybhSkc3L8XrnNYtIrTuhNLBVsM5KqKBmRLpqFVxMzm7MPUL2YtajrEuqz7B06EiedYM+XV9cfkyfxVoC1AI/sPeUs5kpDyEQl7WC0fDN5gNpaxw+PPofDevBZ2appg8zbJxf/IRyOwPHKVgzfkONRDEus2krcNyzh/BNul0Iz1El5eDXe3pvW26ST65sOZ4vvhuPD5S0PHX+AAowQphWR9q3s2EDpHTJObcbR7B8="
variable {a : Inputs} {s : DetSt} {ch : Check}
proof_archive 5172 "7ZjNbtw2EMfveYq5RQIEwnFvSZ0gTew0TVMnTdAeAkPgipQoWCK1JDe7m7anAkXQl8ixLdB773kUP0lnqI/VrndjO25vtp1gSc6MhsP//KSVV9JYWcO89Fo6B5FycBeeycaDi+GnKQ5ezqRd/oIrNJjS4DUvYAoHsBffAvyJlMQV00j9UDvgbI7/LJ+DY05AhP/TxNxYgRHJTRste0+Nnq94LoNbpiDijLtTcDCN2X4Md4PZ2ftfIUPDR0pmpwlk7A6c/f5bG//s/R84sY+/dzD0NIw//g3ffMGezGhDIS7cPYDJEmMp/laCqjGWeu6KI8tr+XzIabACsDIvceK48aXRTE5TWk/LPE9zY3lVpThyppasbizkMw0TUBM4uA8P0uAvFzzzwCduZgVVjrllXTNvORYo6muYmjwdpaEmcQzRZAlCZqUIFWrTLSgxpdk+zsx0bioB30tele94yO6pbmbetQUG7kFJtHNl3YDR1RLedOtY1gSrkmH2rxMlk8fSv/LMygz9ElWfBNeCXJuq9MPo4z9YDI0JpiWosDcz8bzUcPbhzyxR+Dc9+/BXyHC087BIdUlBUVmUY5kyxmHVGonHhUeiMlpE92BXBKtiiFpgUPxrExhipsm3pfPs1WziJOWeV5AmNq82Q3R2tazTzGiXOlnlQ0jfSb6YcStSKxss0rrsI6w4PKFlrLO4UKoFG4t1fZpEiTNzTJaLhx4ilntaagxeJ1gU0j8mk6/DcNDgqspK306UTdQcT60r9YvTJ6xNnzfceigGrexduhPxanAQMobgQVsNLpspQoT9VDBVCiF1GwrN4lG3jMTWXTspWE6qDn2TjHeQhLyD5NPpyZA3pr3tKqOLlNpbA2oRBq1TdrXNbjb5WuJqL+mrkJQ59ncBkTYeN+BDk6tFfHJe/oL0q4ruWHqIopgiOiKPPR62C0VM2So9Sr7pD1KbtLE5YoEmggYIAnYOb9ZinNwbgWFEsiFI7YqrBuENiT/0+VoxenrS7nadZEPQWG/5YuhFGXpxgfKPHhkhf2Q/lHLODkUhn7HaaEP1OcTDdj5th2NWCFAxpDHIOMEQ+y0GaCvjA0J1gmqhtbfi4jkWnl+j5uw52MVVe7SRjDsZdLSrV+HLe/cBdzgQRPEq3w4Qg4NjaOgU8NMR6gX5EM3w8wte2guJEjVoBQbvKrN4O1w2LbZzhhLYMCTcdOoP0NlYH9qjkh4EjVbrQ7PiPAh2fNqK74g9l3rGzCkeYPoZIBK7QCSYD4vEn0Nuq+V3KKXtIS5BJOqDXsmCNpG0fSNkByOc2uTRJa76XxFK/E+Eqi4kVCiHGAPqMli4bDmHZym6kyEQkgdp29DjPHVSJZZuDqrsHyYW4XFn7D0YrSKsQXAnTyriScPe8qqN2Da6KqkaKuSFGF/QhX8ej4Lx8PTBSl3RKgVWsuPUDrhhRirAa1sU+5lRrgHATHFdyBU8xDZidN02fiCh4TX42ffvJjaneCfy0l6GnC+9vRI3py8uBOemyW5yblqeQ+eGwXl2jgxu4HkDzxt43sDzuvB0ils5fG1dEBmNqSD6CgNAeINQ4txTLeQCPysatC5Q9vhc4+0KplFT8SW9xljEAas96sbzHUOLykx4te5BEnF4kTF0r+xKdeX+kUFlo4ahHNq5U/LhtHuJ8iCFKJNVFUKgnQq7WzVFk/TNUN4aVLsSrUlOE5csbg+63TrBr7KsN15XjF8vEDHoy0J4p4D3A6rE4nbcImOnx/TT5qNvH2hNVvyCgPLTAdfvy+di9p1/618="
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open Realization (Bounds Base input hit Safe Kept)
noncomputable section
variable {A R T I K : Type} {x y : Pool A} {j : OwnerSlot}
  {e : Coin ≃ R × WorldAt T I} {l r : Side T I K}
theorem away (h : view (atSlot j e) l r x = view (atSlot j e) l r y) :
    x.1 = y.1 ∧ ∀ i, i ≠ j → x.2 i = y.2 i := by
  have he : (takeSlot j x).1 = (takeSlot j y).1 :=
    congrArg (fun z => z.1.1) h
  refine ⟨congrArg (fun z : Others A => z.1) he,?_⟩
  intro i hi
  let f := Equiv.swap j default
  have hn : f i ≠ default := by
    rw [← show f j = default from Equiv.swap_apply_left _ _]
    exact f.injective.ne hi
  have hc := congrFun (congrArg Prod.snd he) ⟨f i,hn⟩
  change x.2 (f.symm (f i)) = y.2 (f.symm (f i)) at hc
  simpa only [Equiv.symm_apply_apply] using hc
def localView (e : Coin ≃ R × WorldAt T I) (l r : Side T I K) (z : Coin) :=
  ((e z).1,l.peek (e z).2.2.1,r.peek (e z).2.2.2,
    fun i => (e z).2.1.1 (keys l r (e z).2.2 i))
theorem here (h : view (atSlot j e) l r x = view (atSlot j e) l r y) :
    localView e l r (x.2 j) = localView e l r (y.2 j) := by
  have he := congrArg (fun z => (z.1.2,z.2)) h
  change localView e l r (takeSlot j x).2 = localView e l r (takeSlot j y).2 at he
  rw [takeSlot_read,takeSlot_read] at he
  exact he
def QVisible (p q : QuarterCoins) (except : Pair → Prop) : Prop :=
  p.1 = q.1 ∧ p.2.2.1.1 = q.2.2.1.1 ∧ p.2.2.2.1 = q.2.2.2.1 ∧
  ∀ a, ¬ except a → p.2.1.1 a = q.2.1.1 a
def visible (p q : HalfCoins) (mid : Pair → Prop) (low : Fin 2 → Pair → Prop) : Prop :=
  p.1 = q.1 ∧ (∀ a, ¬ mid a → p.2.1.1 a = q.2.1.1 a) ∧
    ∀ k, QVisible (select k p.2.2) (select k q.2.2) (low k)
theorem q_visible (u : Bool) {p q : QuarterCoins}
    (h : (asQuarter u p).1 = (asQuarter u q).1)
    (ht : (asQuarter u p).2.1 = (asQuarter u q).2.1) (ex : Pair → Prop) :
    QVisible p q ex := by
  have h1 : (splitTable p.2.1.1).1 = (splitTable q.2.1.1).1 := congrArg (fun z : Scrap Digit => z.1) h
  have h2 : (splitTable p.2.1.1).2 = (splitTable q.2.1.1).2 :=
    congrArg (fun z => z.2.2.1) ht
  have e := splitTable.injective (Prod.ext h1 h2)
  have he := congrArg (fun z => z.2.2.2) ht
  cases u
  · exact ⟨he,congrArg (fun z => z.2.1) ht,congrArg (fun z => z.1.1) ht,
      fun a _ => congrFun e a⟩
  · exact ⟨he,congrArg (fun z => z.1.1) ht,congrArg (fun z => z.2.1) ht,
      fun a _ => congrFun e a⟩
theorem side_visible (u : Direction) {p q : HalfCoins}
    (h : (asSide u p).1 = (asSide u q).1)
    (ht : (asSide u p).2.1 = (asSide u q).2.1)
    (mid : Pair → Prop) (low : Fin 2 → Pair → Prop) :
    visible p q mid low := by
  have h1 : (splitTable p.2.1.1).1 = (splitTable q.2.1.1).1 := congrArg (fun z => z.1.1) h
  have h2 : (splitTable p.2.1.1).2 = (splitTable q.2.1.1).2 := congrArg (fun z => z.2.2.1) ht
  have e := splitTable.injective (Prod.ext h1 h2)
  refine ⟨congrArg (fun z => z.2.2.2) ht,fun a _ => congrFun e a,fun k => ?_⟩
  rcases u with ⟨b,t⟩
  cases b <;> fin_cases k
  · exact q_visible t (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.1) ht) _
  · exact q_visible false (congrArg (fun z => z.2.2) h) (congrArg (fun z => z.1.1) ht) _
  · exact q_visible false (congrArg (fun z => z.2.2) h) (congrArg (fun z => z.1.1) ht) _
  · exact q_visible t (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.1) ht) _
theorem eq_visible {p q : HalfCoins} (e : p = q) (m : Pair → Prop) (l : Fin 2 → Pair → Prop) :
    visible p q m l := by
  subst q
  exact ⟨rfl,fun _ _ => rfl,fun _ => ⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩
def Observed (x y : Pool A) (u v : Query → Prop) :=
  ∀ (i : Index), shared i → ∀ w, ¬ u (global w i) → ¬ v (global w i) →
    atCoin x.2 i = atCoin y.2 i
theorem pair_wire {p : PosN} (o : O p) (b : Fin 2) (a : Pair) (w : CircuitVals) :
    global w ⟨p,.inr (.inr (.inl (o,b,a)))⟩ = Realization.address (slot p o) 1 b.val a :=
  PairSite.node_wire ⟨p,o,1,b⟩ a
theorem qPair_wire {p : PosN} (o : O p) (b : Qtr) (a : Pair) (w : CircuitVals) :
    global w ⟨p,.inr (.inr (.inr (.inr (.inl (o,b,a)))))⟩ =
      Realization.address (slot p o) 2 (ix b).val a :=
  PairSite.node_wire ⟨p,o,2,ix b⟩ a
theorem observed {u v : Query → Prop}
    (h : ∀ i, i ≠ j → x.2 i = y.2 i)
    (h0 : ∀ b, visible (select b (x.2 j).2) (select b (y.2 j).2)
      (fun a => u (Realization.address j 1 b.val a) ∨ v (Realization.address j 1 b.val a))
      (fun k a => u (Realization.address j 2 (ix (b,k)).val a) ∨
        v (Realization.address j 2 (ix (b,k)).val a))) :
    Observed x y u v := by
  rintro ⟨p,i⟩ hi w hu hv
  rcases i with ⟨o,b,s,z⟩ | ⟨o,⟨b,k⟩,s,z⟩ | ⟨o,b,a⟩ | ⟨o,⟨⟨b,k⟩,l⟩,s,z⟩ |
    ⟨o,⟨b,k⟩,a⟩ | ⟨o,k,n⟩
  · change (select b (x.2 (slot p o)).2).1 s z = (select b (y.2 (slot p o)).2).1 s z
    by_cases hj : slot p o = j
    · rw [hj,(h0 b).1]
    · rw [h _ hj]
  · change (select k (select b (x.2 (slot p o)).2).2.2).1 s z =
      (select k (select b (y.2 (slot p o)).2).2.2).1 s z
    by_cases hj : slot p o = j
    · rw [hj]
      exact congrArg (fun d : Deck 6 => d s z) ((h0 b).2.2 k).1
    · rw [h _ hj]
  · change (select b (x.2 (slot p o)).2).2.1.1 a = (select b (y.2 (slot p o)).2).2.1.1 a
    by_cases hj : slot p o = j
    · rw [pair_wire,hj] at hu hv
      rw [hj]
      exact (h0 b).2.1 a (not_or.mpr ⟨hu,hv⟩)
    · rw [h _ hj]
  · change (select l (select k (select b (x.2 (slot p o)).2).2.2).2.2).1 s z =
      (select l (select k (select b (y.2 (slot p o)).2).2.2).2.2).1 s z
    by_cases hj : slot p o = j
    · rw [hj]
      fin_cases l
      · exact congrArg (fun d : Deck 8 => d s z) ((h0 b).2.2 k).2.1
      · exact congrArg (fun d : Deck 8 => d s z) ((h0 b).2.2 k).2.2.1
    · rw [h _ hj]
  · change (select k (select b (x.2 (slot p o)).2).2.2).2.1.1 a =
      (select k (select b (y.2 (slot p o)).2).2.2).2.1.1 a
    by_cases hj : slot p o = j
    · rw [qPair_wire,hj] at hu hv
      rw [hj]
      exact ((h0 b).2.2 k).2.2.2 a (not_or.mpr ⟨hu,hv⟩)
    · rw [h _ hj]
  · cases hi
theorem upper {u : Direction × Direction}
    (h : view (atSlot j (asRoot u)) (half u.1) (half u.2) x =
      view (atSlot j (asRoot u)) (half u.1) (half u.2) y) :
    Observed x y
      (hit (atSlot j (asRoot u)) (half u.1) (half u.2) (Realization.address j 0 0) x)
      (hit (atSlot j (asRoot u)) (half u.1) (half u.2) (Realization.address j 0 0) y) := by
  refine observed (away h).2 fun b => ?_
  have he := here h
  fin_cases b
  · exact side_visible u.1 (congrArg (fun z => z.1.1) he) (congrArg (fun z => z.2.1.1) he) _ _
  · exact side_visible u.2 (congrArg (fun z => z.1.2) he) (congrArg (fun z => z.2.2.1.1) he) _ _
theorem other_half {b i : Fin 2} {x y : Coin}
    (hne : b ≠ i) (h : (pluck i x).1.2.2.1 = (pluck i y).1.2.2.1) :
    select b x.2 = select b y.2 := by
  fin_cases b <;> fin_cases i <;> first | exact (hne rfl).elim | exact h
theorem lower {k : Fin 2 × Direction}
    (h : view (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2) x =
      view (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2) y) :
    Observed x y
      (hit (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2) (Realization.address j 1 k.1.val) x)
      (hit (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2) (Realization.address j 1 k.1.val) y) := by
  refine observed (away h).2 fun b => ?_
  have he := here h
  by_cases hb : b = k.1
  · subst b
    have hu : ∀ a, ¬ (hit (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2)
          (Realization.address j 1 k.1.val) x (Realization.address j 1 k.1.val a) ∨
        hit (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2)
          (Realization.address j 1 k.1.val) y (Realization.address j 1 k.1.val a)) →
        (partitionHalf k (x.2 j)).2.1.1 a = (partitionHalf k (y.2 j)).2.1.1 a := by
      intro a hn
      rw [← half_off k _ _ (fun hx => hn (.inl ⟨a,rfl,by rw [at_read]; exact hx⟩)),
        ← half_off k _ _ (fun hy => hn (.inr ⟨a,rfl,by rw [at_read]; exact hy⟩))]
      exact congrArg (fun z => z.1.1 a) he
    rcases k with ⟨i,u⟩
    fin_cases i <;> refine ⟨congrArg (fun z => z.1.2.1.2.2) he,hu,fun l => ?_⟩ <;> fin_cases l
    all_goals first
      | exact q_visible u.1 (congrArg (fun z => z.1.2.2.1) he) (congrArg (fun z => z.2.1.1) he) _
      | exact q_visible u.2 (congrArg (fun z => z.1.2.2.2) he) (congrArg (fun z => z.2.2.1.1) he) _
  · exact eq_visible (other_half hb (congrArg (fun z => z.1.2.1.2.1) he)) _ _
def group (k : Fin 4) : Fin 2 := ⟨k.val/2,by omega⟩
def subGroup (k : Fin 4) : Fin 2 := ⟨k.val%2,by omega⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
proof_archive 2662 "7Va9btswGNzzFDeSgCEgQqekTtGla9FmLAKBsimTkSImFGVbLgp0CjoWfYGsKdC9ex7FT5KPlGSnRWzXQ9ACDQ3BEnl3vO9HP05JY+UFUuOcucDHHEd4o0u8+HQAGkzR9VTLGZhwp4VxOKez6l0trJP2VDuJnHNIPVFO9X9zDAMZezMbjqNAfZtW0k7lmLSaTosp7fbRYu+lKPRCOG3KSIzHVlYV8WLk0VQUHHP+RMI+iCFS79vKTJcSpo+GiZlooHgUI6tLpBie4FVCQCWmEkp6opKWTmkubZKRqGQFlVIRCIuJNfUlclq7+4mqTiuHNATR0muCLb98hhjg7se+YXXJCAnZlbkdCAhOPm5Xik9mpNlthJxcf1tJskvaWHtwZwE52Jyqcc6pJtFhdAhBeX4U1vwG62vshy6dNTSnym7CzvBhef0VVy0/MVlGGgn9mC+8mvvKqxIs0mWB5c2tGNisGKRNYAqXWCnGZ8eQczFyBF/efOd8sIpjm3TzQNrulm6C9Fkn3U6OTDmxr+2kVVx4wUUbNaf2DFDq6647c7w8Puk7nbbbQI7DEXuBPg6/Lsg3ITaS4vW+A79UtLcMmQ7brm0UQZTuizaEbUbilZFHIWHLhz792IBcY1VNnvbz0FN3gOI9HP3KijvWnyU67qrUpft/D+df6JDnLn3u0r/UISsH8iqZ6kqnhQQzjr5OEiWKzH+UsK2P+iBH7196Mx3cAw=="
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}
  {a c : Check} {u v : Query → Prop}
section
variable {x y : Pool (Base b)}
proof_archive 3589 "rVfNbttGEL77KeYoAQQBJze7SpG6ByctYLcO2kMgCCtqpSVEkdLuUiRTFCgQwDByKnroNUAvbYHe23MeRU/SmdklRZFyYgOBDImcnZn99pu/tbE6j2yuJdyIlYSBmsIZFPFMwnQIgxIqfL3OsgQGXwlDwiEJdLaGQkktTwBkukVRGZ7CCKrwFCVbkRgUDdaJqAAdlsOwCFk42gurWogGyqL67u4XSMDqoGNoNAxC1KC1Yc/DwSq6EtvezijqWoktqmrbU0VRV1VbVLV43rM+LhS/0lIeA+WXTqySmZYrMEfYVW3eiFcOAfkn2kcwrXDrbGpFnMLu/V+qDCb8USJQOlB29/5vUpvr7I1M2e5Qv6r1ZaDyQJmePvnXBbxWYxAWVAlKgNIYDoqJ2Eq4ZP08ZXph9Awxe6pDq0Vq8N34d1OtVpQNpYgs7x6o0iupileDS0Rei6QTKV0Lcq8DE5gg0IY44iRcLx1bLYKGvYCgUjcQKKp5zNN5lszgOhGpJbnOMnstYl1TwLkYqBADh9/ajg8RmHhxBMJAFV0YmZ718pxklJwAPy2ofHBbOftB6nhehS+sXP2Mjmhhbs1Vbg/9wQK9dRcqXsD9sSLO2DHiu5p3LPu4NHvr6FYHulVbt0MeG9aEFYFajE9o59UasjSp4DW6kBqBBg2b6giPaZx+Fi4dZ9Q2Fvh9ByI8DfxjhFW1u/3t8YQ6Mr+XIonfCBtnaXhTA977aJuBgKhphStpjFhI43hjmgat6hyGTxBiS1I5iQqxhxKVS7mve1+BSpJEFSzxYWjDe5Guc2s8VVTEsq15vXwZzr5hCcdMjs/rpeTphdC6upqf9/KfoMxiPIf1B4lTqzNMiJXTdWuB/2nQG5UVKZYv9RE+h+KqwbBSpLx8eGL2E0cKHakHzZwB0XwGF0pGS3zLgdr8d7nUFceZBlJvMDlOHphSqI858ZnzidrxWqa1WzPDh29jpLXXAQJa3L27pU15J/9ab0zmmwA+/AM5bFiCj1v36IqBNGLEm2RTkRybvTHCbEyNEggA4mHjgAEWiKNwHSKVsx+ZrB59nkRC6G3dMZ+n5iMNSIuCTND9Bkbe6ohdrxm17JpOEmVphBh6E3SgMhRcTY3UWzwdZRJmSt0tNHUcl3J+xlJSkQIutGvqonb/kZLnDPSl2ipU4zuaoi4p53EqeRbSBAu+nLg/mm4AH/492h+eHO0RTqrGzs6VowGLVGIyLQ0ssfANXaNMCQZh5qC2fOppNYmwhgxwc93dvX1Qjtz92SQIe8E999eKONDzJFCxv0341lSzsGFZhp5UTDXfIKkVSqaJvU+0XCcOgdPHk5jSa7t+xbD4doLH2r37455FVVu560dz8xioTf3U3bLyW5Jnd3sZ1md1QNPSl+3jqwqP2GQ43Z5ikLQX3p8wDEyhdAQeMJNW929YfXJD8HzA7vf/CPyBa9Vpg5dUhAfeSbKfWmaNfl1gNuQsaAQVCyqXi/sNqLOZEOt0BJZ+0BUW6UI/1ws/SjC09sAkYtCW/2OoY7q7/RV9uZBGB9p0AUd1HbqGynspg6WPfjYuzThkE8Ds9Jb3j0thlvDyaRiJJHkFX0t7g6CLT1rth2y27oEOFF0cO7RID7oeMY8b4q2hbdZJbOGL82f+eJilLtUpvSb8kfzt2gDf1PeXrRoBPeCkwnS3cs0GrH7yPw=="
end
proof_archive 1116 "lZK/btswEMb3PMU3ioAhxB4NZEi7pOjiyAU6FrR0KRkrpkJRktWpQIAgXbv0gfomfpIez1KconbaSgN5x++++/FPQTfwVJW6R2JWmKOzBWGlkBAHC+dKJG90Landtwdk+PkDH50vi8uAD3jHwhKepctYxwm8V2fgL+msFwttPXaP33HdkO9ZXnnbcv6toXwtCwvvKoX5BZftnr5ii36C1lIHQrTe4uJl2Mca6RDFGvkE4qjFS6a5TJekfW7Am2LHKOQN2jC4CNxW/ZHq1VkdfJOHhoPs2LnMhRedIU+M4Z0LnIsst2gm41lySaLDsuTFW57VWZQ1KjbU5Q2adHqYzoYDy0iX9osO1m1SXRSe6pqLz3Gufl+7skVBG3HklrFYjEaI9UmIqyhbR4j7RvtAHut0JiQv49dxpqyZpq0uj0JJB0aIFqPn37mu98qlDSR4ZD+bYIbhNZgZw5xCGUz3NMGQ83SHyvS1zTW/acNc2YijJDg4LJ5lz4LxvkunC36rMta8Mj4Bvgl84t+08tSMhsmjLneb3PmCt9lFp1alUyRNVTEZB8yRnixX0q7b7+Hfzfclg7kZLuSo+cqF4O7+z32oGezvD4d8pMMv"
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open Realization (Bounds Base input hit Safe Kept trace)
open J8.Extra (first)
open S2795.Red.Gen (unif)
open Bgs4.Ext2899.R97 (probEvent_eq_ev_ind)
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
section
variable {A : Type} {t : Trace (Pool A)} {Q : ℕ}
proof_archive 1129 "nVPBbhMxEL3nK+a4K5lVk2MgoAghhFBFW+CE0MrrdWKnjp14vU1D1Bu/wLnXInHnzqfkS3j2bkmDBEJoLe94PG/ezLNdyxmd6qahLNCY3nkuJGVnzhma5jll53DuP3+BtYHV+2k8GRD9+EYvjau4ocw7FxoKdI44xc2VvF+sW+6D9P3ynDaDoKTzcknWlRGF+CUSn/Ig1D1qd6C6wX7cjgWGiM9BTLTTXVk3tBNx/7mS4jLGtliE4r0N2sRo0iRUB8kW2HqzsdK/NS7EOldwoIeztkJQMYzTCL+smKGXRTHMeyCvYjlc+whaJ4J1K/02pZ9Q45ZQ7EJyoz/xoJ0teF17iYIXdIKPV9BxnFJFNu/qVoRpSELNKJtx00iW5jz/g5M3F0mqIz/7PWpTjGiR52hiRLHmCVVb0GobvCMlYLoqcG1pf3tnmDL7268pyHMrVCmU0zj6RafFSdf6rLUkafKUIFZ2dvmikPVcvi6ts3K5ClvsZdWWail0jRLyIwrPlP8bxfB/KRS/kqTiDdD0BKecGn1AbJnC0OxRz67axySvuQgAFQGlNKWBbZHKy5m2SBZhC1Zoa6KVGeZzJrxrGm3nVKYP97RoVyvpUX8KyJGuvyCRBcccsRhqzYRiqoXEnQTsWYm5G5F0Qx94KL3k9ccjxTA4UzwiYFZMVR0mNSEO5XahDQR5ZWt5TYZ4R8GO3J6qX8zxuX7vVciEs3M/9XO8wRryRkSp7aoNyNTfovQSOC5T0guS/2MC/yDBiKpDgmrwEw=="
end
namespace Upper
variable {adv : Adversary Sizes69} {Q : ℕ} (b : Bounds adv Q)
proof_archive 1421 "jVTNjtMwEL73KeZoS5G36XGlIpUue6mAars3hCInddrQNAm2mx8hTkhIe+XCcffIPgd3HqJPwthx0rSAxCUZz883M9+MzcNQihLe6q2QcD2FTxquYXUvhYCrK9BwfHgCFmsF489w/PoNVloKvh/xNmzJpTZRKxFJoReigZ/fYbmbzW/YSqPtnocDTaKFU9zleWezmUdrEYOy0ApIgSUsc/WGmlJktDWex4cvLncfhIlHAOTVx0NSMi5lXs3zbCM7jap4AcS2YhsoKJC2E0o7Hyni1MFSyrTkmULIHjQ+ZKsiTfRMD4HGtAsZYRm5FPuu9IDrYfVEnRowvZCuwwIUZT5MQbmSsDZkMWwwuUr2Bbxznt5lHU5RJO783jK3TspkLc6JW6Y805Y2OyQkzdFXIXUCE+n89pBBZRITUrGdaDz8rSWvlFexKKf45SV+pPYGlVdMScom9E+dTxE1yUoD2xjY4+OPhvnM98x3ciZNnISy1zLeo1Gmmv0eSDNwmpiEp4N/fHzGqFTEOsCEbRNhY7lDvUw229bQDA1uZ2eH2mg7Vl6rjdvEuZZOIiG7sdt+xytqFCHTvBDs13MHsrAQeZ4CMXghbTfYDOViDNbnJVcCnew4FhD+cxp1Ow1C3EQLqA1tyK1nBCShttRfmieX1A8gTnz6bgSOS78nlQ7JrP+LzPPNv1z8+rJzpMKN2VIUmtKxbLwCtgPcn7ObMLhPBQR9sjjJ8A1B7uHWSkAWhtXu6qRCn5tOPFun1sLyGNv5ICKdlAKCU0njlinWGxFS1DzSfw0keClhh/lMnukLIDuPWF1gTmP7drmHhbatt8YAtsYhMk/VTG5gKfM1i5WGLR39Bg=="
variable {b} (hb : wide b)
proof_archive 1128 "hZPNitswFIX3eYqzlMGISZnVgAtNYDal0wnzAEG25LGI4j8pcRy66yZ9j0K76FP0UfIkvbIdNx5SSjbK8b3f/TmSiONa7WGKVzxEcLVIFITcYwVWGtEii4OZVCmE0XtFGh7wXNinAOzQHQsDthBWIQ4CIswAoxwaD7sAcAh4Qx9YKXT9AQ3fC2PBGm5rMJ46i5JyxxPX9qXYqq6qE/Ur4VhFtVY7VbeBL0qYvtRWuCRDXkj1WIutQoVGu4w+fIElBCSi92CSi1BymsPreZErr/apTeHsm9Qxma3DdSjCOOgg/jB8vSDYXXjXL2cpcqmlcP9dENOkPeocq2A6lJ/mk7a0Fu8ELZ0MOOB8+jEKvPKhJGq/P0R9k5WPodzz6SuSLPwbvRX1RskxnGb1sIrykoy/o998yARSXVvacbrLscbRT0bREY7U4ogrdo5s7Bi/f+F5F3vMvGfNR+9GpG/rhEQYYz+n04swuD/Vbt6EkcaYH0/Sup7I6iVRw4np0cVt357kjoQe0Qn3OH/7TvLGA392wH5fKXIIxOHkFgwsloZ5b75HpNzSxBdq77ml+IV2bxxv//EomC0NBcfUEw08J9aV0ga9G8Mjy7ooCrn623Y1y1pJnUxrbuj4kQqBHem0oNrTa3b9XpZGWKvJFq5Kq02Rw5u+85b7hRxQhVd3eehDj5fs1hibW40fO5G4lwdczf4A"
end Upper
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open PkF (All FShape fshape Tip)
open PkF.Menu (ctx below_ctx)
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Wire (queryTag)
open ShrincsGolfCandidate.Match (disc mem_disc)
noncomputable section
def High (q : Query) :=
  (∀ c : NodeCall, c.Ok → q = c.q → 4 ≤ c.k) ∧ (∀ g : GuardRead, q ≠ g.q)
def Source (h : Hash) (q : Query) := ∃ d e : NodeCall, d.Ok ∧ e.Ok ∧
  3 ≤ d.k ∧ 3 ≤ e.k ∧ d.q ≠ e.q ∧
    (merkleNodeOf (h d.q),merkleNodeOf (h e.q)) = target q
variable {v : CircuitVals} {p : PosN} {q : Query} {h : Hash}
local notation "T" => STree.fts p
local notation "C" => ctx v p
local notation "K0" => (posULog p.val + 3)
proof_archive 10082 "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"
open PkF.HT.Trace (TwoIn avoid mem_tape)
proof_archive 1318 "nVNLbtswEN37FLMUAUNA212ANEDTol2kSZAa3QSGwEhDk5BEySTt2A66T0+RLrpoT9B9j+KT9Oljw7GdTQEBGs48Ps68mclYUSl9zhlFczqhc+PSmQlfZeEFRTU815W/hKlgfgmOZYnDCocbeS/w+yS9ppPTAZGaWZrS6VtgzYKzC5aK5jQV8YTDe8SJIqOAWD8+UiqLwl81cUVRrIKnWlDQbMm3bzTu6BhIxCZbwDcVxIVnWokBrlWOy76MpKgmL2bbZtFX21c9pxr0K8AA52uH23MaCTrtHDcoqnl/JOIga0aldLcEjWNlLFP0mcsqdlwXcvmsbvBtKjmgvh0fvn6W4BPxa1D//UPGBldBqoQc6TZpb8qabrtbQz3ehRkAO1CqpZ0gqV3hRuLWjM9Qjq9KBlKGHlzdBWksrZ9+6XKoef30uynO2IwXeLcrrCdKKptyz7abT2WL5TapZxeUY4wFiK/qYCrbjkBiK8tDo5K68tS+Od72TqZhJovnfXvo+/aNogzWZZXxOeghp27OWXyVizaXB9mHgdQL2CW7vODGAxFWtP7+g2QHjTTvx/daAd5p0325GRecD0Z2tJ2Du2WSVmiDJG0Hx2TZzsTwOv8YKydLhhAZk86OimN5Aqpx2ycGIy+gDaEsnDZqzeqaXQKVspcmPUphvZM2F3vi9SpsBYSdw34DkX7C0zrKNnik6o0kh4o189WNexR5PVOq4DYcqWGKnX0l9tZ5tNnjVu3tUt3//zR1qx2SnLGI9wY3mgREs3FNFrxAjyBkTSlyuTA+NCwfCi7Pki4TXYqh51o6GZgytId03uyZU8XgHw=="
open Realization (Bounds Base)
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}
proof_archive 636 "dZGxTsMwEIZ3nuIfE8mqQGIqKgiQgLEDTKiynNjxWSUOdVxaBF2R2HgDGOEJ2HmUPgnnNKhCCDmL7/7/y93vSKYJpgY5S3hYYohx09wgO1GtQZGv8OBWyKjkxqny2mkVDajALZZwmOVcv0jWGYYjFPc7QFNE5TzWr+9SSFGSkP2hWpBev34kJZWsDCX/pAVpLFyk5NCsSMppkj2mSiW8UKIQVAlqucq2r08EUzlvuv7cgwfiD6NDHEmRCvbntjFsLAtckxhPzwe+0eYsqNrIGRsnUJFH6GTAz0T91SxVyd3pb0iWKHaugpbqVoUImw/2/uX0tvXTC6jdqOpORerO8OycRuLVrZVVmgpU/VJQ5IxncxPuL5XlnNfPb9jdpN2BjbjyrfFxv0NEZScH0KZ02uxsV+iT0pApbs4mY2yWlY234TjYLZ90PohB+RbdloyTKS/oPM8H5sbVot+wz9km2H8s+4fVpcZ55ellvgE="
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open PkF (All FShape fshape Tip)
open PkF.Menu (ctx below_ctx)
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Wire (queryTag)
open ShrincsGolfCandidate.Match (disc mem_disc)
open Realization (Bounds Base)
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace Pack
variable {v : CircuitVals} {p : PosN} {q : Query} {h : Hash}
local notation "T" => STree.fts p
local notation "C" => ctx v p
local notation "K0" => (posULog p.val + 3)
proof_archive 16709 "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"
open PkF.HT.Trace (union_one answers_unif)
open ShrincsGolfCandidate.Match (pr pr_card pr_mono pr_equiv ex_prod ex_le_ex)
open S2795.Red (Gen.prob_uniform)
proof_archive 1777 "hVXNbhMxEL7nKeaAxBpFS5qqtLSkqKC0aqWEn/RWpZaz8Wbd7tqL15umiCNC9MYFcYITPALizpuQJ2Fs56dJGrWVvPbY/mbmm28ck3CleQY5iy55n+ZaRBx2K4B/QR12YfzxOznf3IZHdolDcLITNkdGs9BcqWOZl6aYnILHsP1khxBowPyMymG3Ab1rBCxlrNL+wh5a87JIaMQKA8/29kELOaiYSUhFxtIUAob4r5nQBL+5hiAuJcTQ2IdOorTBKSMwvvkJ90U2CyRKWVGIiKU4T9iQQ5JYF/psFRk+wIN/v79Bx2jOsq7146hBcra3arWadzC++VUbf/5BLD/ejJOshWPWQj6mfmcUOHhn8O4jhLkTr4F8z+1fydK2AwapdEZlmTlAfQVnSdT1cx4LydGpUJIqnFH8tzkKm+Oq+cKan1N3t3dti8ILSMQFesUbcOE2/v5xPnKtes0hl4byd/Q914qKOA4zrI9FukLExKIl4YZF6O4BH7HIQE8ZmvIpkLcFc6xMSbUMUCch1lQWKARZXHFdUIw8nlQBvBy4O4qRBodChnyEoJGSA32gB/5AiTmcioy3XebhkKUEOCFkDnNg2bRHR/ZIxvVlytuqz1/F1gIs3CAQvLjvUP0W4slm2EKhhRkOFNXgIVatdReGV8JgnRLuVpaVfXa0JG8vgma7/ZazNEw57YuhrQ7NyhTJhyAUEtvqlnIQaW5EzQjDJS8KQrq3VYuOTo9bzY6zzdrWrbCXokni1Ip2Gursa8NbzmeaxkTGrvWnGK6fg/p5fWPlnjWu3Pep2QwfLmYGaNVxeis4uuhP8zxlkX8DGjhOxJa4PeRx/OkLrD4sqPpqp779dCvs8KjUwlyHKn5TPeIytGp2EsUQqm1mwojpvu0SJNZc55zaddUFtHb30C/8ZlH27KILzGB8lVlfB9MSq9h+bP6TGRYbAlt1qaTkA8fIyus7TWUPclUII4aYBFmSBcGO9i+C73kf3ZJf60jFFFGWdyQzL1Ei68yOg7Vgi6EsY6gYybPynD0jjprpCl+Svv9VWaASYSv/AQ=="
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}
proof_archive 2402 "hVZdi9tGFH3fX3EfpSKU7BaaENgu3ZBAG7o45DFsxVgeeRTry6ORV9oSKLSE7Vvpe8lLoe0v6Ht/in9Jz50Zy7J3067xIs3cj3PvuXPGRslay5JUbijo6RnN6rqg4FK0kuZhSEGOtZd5Ra/xrFK8PBfVIl8II0nNqaGeclqH9OyE8PdG1Rpx0rpsRGqoj0/x2YiihWGQdRW9o/MvsXxGQRO94/DOpNUUxJmBWciLRuilNDbsOc0HhFZig3yK31W+VKRSLNZzI4Bs+/HPJEqiVEWJ/6gySrYf/7LWbFgg2MBvjVgw6kD2qRLV0pbQh2N8ifIyXZdvjJaibGkOr3NUyJ5oS5Jb7x72+obebj/8ApdrH3/DVsNYsF+9tRV01aKQfhOlDqi/gYHHcNS0DfeqVV2WwYdfbkPu19HKaUgJQnRVVhcL2vkW9bL16Ga6XsTlKpZGRC/WXb6J26EsE9E0xeD+M3LZs1vrENgSNuh/YysO6TY+xfeMG6/Kk4XM6HUndS5bjMIcvbrJFzwlbL29+wHAcjRroDXp6MExoe2HX483Bmxo3gCaVpTyEoPoPQZrvwYF+sT4OW20XOSpSeQaGABhB0gBxvdI8h7L/f9MqY/hdoK2KZDSGqGtFIgi3+y8Qrid024cx2n0XfdxPNUz3uYZ73jGt3c/Av/9Pvhy7/6wSCbJB05+fg8OLGmCiOdxCtDud3uM+uBYDJGO1BCpVaREpKQ/Es8L0bZ5KopYNm1e1FXSNjL1rM9Cd576aB2pPtJZsfvCexwYJWOjRdXy1FZL/ZVe7gCAFB6DAdA0OqYGAh2IaDEgRBiOVJo8XdFbaIsZGjlKzvV9XqcatGPQyUm/a3VD6+gTnG9//p2Cb57GL3pAjk2NMmn7029H2sLc5VVu5Cuae0JtToftlZ9yvxDX2UtrbM+gs72qK1k2Ztgbo+qRzccU7Nsu9DwHFj1QEoJj11gtkR+puioHI6IoXIXNvsZPVhic0WcUTGq8qb+umg5y6it9RE++eAphvUhCz9sFA//nb0I9urZitNe0RuN0QTAmsxha8bh2Zg7ot8KkKoZtA6FJIEwJPox4xXht/IkwBsexKFhFbJ2w9WNuw144nZ/lpJG6dIo43h6r8fYYTWcUQGjpEhqNbmR4dApuafDyKiljZZse/RXkOXdRnP53bL8nYPZfTX3ELXWwbgHLRiFO4Jsn3V7GkB2E7MH0KL0YT1Nbct7El8aE7CYuFXqRzFFgdCUM3lqT1Bker0kgXDdlppCJDwcwZV3VzPto4xjPeDpxwtdu+Fwb7UX3IFHhND48pxIUXSS7IAe3tLHjqdaTHXev7BVcHW6v0NqJ/LEacm52cjeYu7z29xjP3MHotpb2RBjWPHs/N3hyPVLW0uuXcuPPfrj8bmjaZvwEaq+Q/Oy7z5/YnwMHuwl6QMmehaa+OaIkwlW8kgscjDzFz4N/AQ=="
open J8.Extra (first)
open Bgs4.Ext2899.R97 (probEvent_eq_ev_ind)
proof_archive 1741 "jVTLjts2FN3PV9xdJYAQ2gBF2ymmBTpwUxTtoJ50FxgEJV2ZxFCkTFF+FN0VKGbZP8g2/YLu8yn+khxKtmfiTJJaBihd3sc59xU1+8AtVX7NgWvKdEuX9KuKleaeMuuXpMuc5jllW1z85r2l7AfVM5V5fkH4ZRryxoQ+0s9fF6WP+idT1+woO1oXfoi0zWl///pBcXDdUFrT6xT0TDOny9H1c+tLhXjB+3gGRiu7Pge4GlSIHN6VzmmbAo/+9vd/kQHaH42juRg/O1oJulauNrWKDCNItlBa0eUVlTuYhQpse9K0MVHj+JM0pG/+I96qKlJhHBCO6etJ4kECt6RTbgI3xjH5IE3TSOejNG0nLTexaLtAzeBIO7r6jr6X0PZlVMC1f/Val58LHYQVlRZB8Eq4pdBL0QmN/53Q9f7VvwlewqHVGqgrkKo0CN2/l8viGR4Us7rrT5QAbUMvebX49kDiF9MDE7dSdR27Wgaz1BFcTvLKu172bJt3gDqhV0K7z4TmI6S26JSpkQHA0RW0pwBQPuhDEUwqPeL6AtYwTkSTm9BY8WH+uE3Gj5JwEQ/dO8bMdEAabrmzajdWP9OoIs0HDiYVEBI0sDLhoKLqNbrjmBPLceqMuOv41OLp+iArfIM3gyaRp7w7mKQukuejIej3MHCyBp9rq/reVMoWKpQmBhV2JEUMZm1UonRy1yaDW1bW/KGi8a5opzmUsKn4ADjr9G70RjqkLkuliWGoog8HGjPKNu/NanL96Snd5Kdh+R+TuslP0DkFDC9TT4fU0k+FCh/eAAFjVXOcbTswBM8FXY0gKDmd4fLFs6+++bK45bp4zg6mpqEsBZMpWMp1jmoszjq8C76crdlFySvJa2lcLR6n16oNlZTxttLKLXlsETTkE2aLyWdjLybPmhcPA549GLTe+QnYJq2CTUJ3XK0o7waiPC9QTtdPy/ORLfaE5XGFyIMKZaquIZQ4KFuO21CO3OXh0S7H9hg3cYKV7mQXxJStF1wNwcQdOncu9n//Q7Obm0Qf3+mQTsVrhVo8edkOaJ4bFQusv4jl5RwvAWxxqviQko2A3kll7UTaYPDB+KOLNU+1n21BsIi+oyya6o706kjhOG2VCrVEehekIoKdNskZTCRneks6bwE="
end Pack
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open PkF (All FShape fshape Tip)
open PkF.Menu (ctx below_ctx)
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Wire (queryTag)
open ShrincsGolfCandidate.Match (disc mem_disc)
open Realization (Bounds Base)
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace AuditLog
variable {v : CircuitVals} {p : PosN} {q : Query} {h : Hash}
local notation "T" => STree.fts p
local notation "C" => ctx v p
local notation "K0" => (posULog p.val + 3)
open PkF.Menu (Box Side)
proof_archive 10724 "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"
end AuditLog
open Realization (Inputs Safe Kept)
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}
  {p : PosN} {x y : Pool (Base b)} {a c : Check}
namespace MatchBit
proof_archive 13856 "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"
end MatchBit
theorem paid (hr : Replay hb) : PairReplay adv Q :=
  Pack.paid hr (MatchBit.queries (Realization.matches_trace adv Q (physical hr)))
theorem of_replay (adv : Adversary Sizes69) (Q : ℕ)
    (hr : ∀ {b : Bounds adv Q} (hb : wide b), Replay hb) : PairReplay adv Q := by
  obtain ⟨_,hb⟩ := enough adv Q
  exact paid (hr hb)
end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Upper
