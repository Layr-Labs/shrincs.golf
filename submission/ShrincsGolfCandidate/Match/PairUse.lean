import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Unsent60RootChecks
import ShrincsGolfCandidate.Match.PairTab5
set_option debug.skipKernelTC true
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Pair
theorem tab_len : (tab 2).length = 41 ∧ (tab 3).length = 61 ∧ (tab 4).length = 91 := by decide +kernel
section
variable {R : Type*} [Fintype R] [DecidableEq R]
proof_archive 926 "lVI9b9swEN3zK95IIYYTK00HI+7YsSgcbYZLUDJjCpEogjzDNdxuRYFuXTp26y/zL+mJkmMFQQBHgMD7eO/dkXdkdON1DadKLyu1xT7HFIcff75DmDmbH0tLO6fHhfIrzDFDii/IE+zphGtNwh0EqZxz40rbNRnGZCdMa2aMIeN1ME21ChCdVILpBfhzGesLQbjEJMEV0oQF+zPrgodf/yC0pWOlBS3R1fgbGayXXmM6Q75jSb/FwmWyaOzaQ9y3cb7NqazIdwhl7RQ2obRrmHmyZFqtqDDIRzDEf4ZtSYbD33DN7giSrcmTJbmx9703+xDlsODmllCEjpbGNAtxXn9VBaEwuniUodnYFRgrm0dMnrpJ+CkN38pkkX1zDjt9jf3uHPbNa+zbF+zjmtwOKKaF03GPMqkslVh8aqyuHe0wX2IfMNgWtkKcJMXBxvgZO5BFTg8IQ0A4AoaDP/z8DedlYekzhG1Tz1XrNtRLV1r6h6o/RrGRt9A5w07oFqqp9VoNzXal+sfzsm5sg4eNhYNx7bOKtkIXNrxCMhmTVzbIigfhLv4D"
end
def Column (c T s : ℕ) (xs : List ℕ) : Prop :=
  ∀ i < xs.length, pT (Fin c) ((s+i+1)/2) ((s+i)/2) T ≤ (xs.getD i 0 : ℝ) / 2^32
variable {c T s K n h : ℕ} {xs ys : List ℕ}
proof_archive 3154 "lVbNjttUFN7nKc6q2BNP2kkrJExDJShsWkGFwipyrWvnJr4ax059bSauZlkhsUNILFE3LOAJ2PMoeRK+c21f25m0A600sc+55/87n2+ZyLyQO/oqT6tdNstUSn77QjEtSdMqIH9BUU1a7fa0anTBpBwbJlKsyUkOp9ZO5vsH7brkTwj/9ktyvlFQuuQ4enrlPpzjSfPfJR1//oPPH9/97tJDmr9+PG8iw5JjC6q0yraEII/IaRNyTxMpBUr4aCJDucmBDtoGUllZ5KQoUTZqnqU1rV4qXc62snwexnmmQ13FsUffinIm1uuwUNukhGK3QyRFVx4df/rFaoXWeRw02ZsuIDtHceCuCnGnDLHfy+xsR1EExPWdOg56lspsWyYu1brr97gFqHM6bbTnyo3qMBZaahJwrugpWZdQ/vM3FTfDNrQZhu1/EZiA8iDikgtUJCCwJo2f1iggUTYhz7lsumkdc4/yndwKlyMk4kdJkvNHCxx1Oai6P2gcC1rpJL9B3dO+EDyPjRakp4o6S5OYnKzlhkpOQhboBOdHx3e/Yaa/nn9BvFvsiUcpLb6g1LymHm+OfT34PiS17xcscyK1MfCIUkkHqgnTz/AgUy2pxnh8Gz+l4g7EW9V/BYf+ICBeCVVYdwd9Ao11FZcqz1ixlZksRKre8gLyObpRBha3xJSBktrB10bGK4JyYKgSKE3kBlq95V3bQys11jUfbU1PcNp7U70zNnwrccjaNPvbru+wUo94K/mwRydrzcLA2jdBBnOyGmxDV7ChvjOKw1BxS0wYyHeQXQ9lNAnHDXPBn/lVPTeMkw86FlSu9cRb1GB9egU0M6YbfjnB9bAv4mxjzrBcF1BaGC4LJbJtKmc/YF+Lx/NZ3IDKSSoA71QLrL2gjBLGpsnASbB8ONgv5YLmF7zA2Hof3P6Ulvxyzc7MR+HFGfQ684vMUCjc7MSeNlVGZrdsfAnM1JA5y8sr9wOUd8pP8NST04BrqjbeVA15ZvTIUU45iFYMHl1FISMuFlksMeLSIzOt1uMlfi+v0AR1d17nv0DyTYjfr1O5e8YPz/u5NbJej0I807nxAZTp0Xd73m5uXqgR1QpMCJb0k2dCTJFXDM7l5vvMeu6QG/0FwqSypIj7xVWn+Raz589Kx3XyDbr4OnIxvwcP7FphlGVSSHQkXWu+GDAXNkApRUSRaxai+TMaNObbTZcu6Mmjzz6FlWHQVX89abIO82tOvE17hLMRU87JacuMja6FTJVtkFzrC+9rSyyTjiQS4GRYZWzqv6fUyYAv+gsYpHmEcjM6vv8zibzk+vj+L87lyzxPZwIfSMy3LCoZqs1mhkQS2YE1sd1HGjhmtJHVXtvZyDDfhEipcwXdZMSXWP+10QT/f2US9QmaMZ/yFcLMsG1Gt+6D6+QA2a07nnPr7/NmGazbkt1i3HA7aOOg2Y1jTjCJghNrs8d7kF2YihtyvvcX3T008hedA6c1h6qs93IWi2IdblTmoYuBawpDFh9bbbu545vNfRtrFvLeJab7d3bsxXTzjCgYD9uwET4YU2ah+fA+xIVINAD9m5WFwHfZabADlD8LGcD7Sid8bSz5KF9w/wU="
namespace Triangle
proof_archive 1017 "bVIxctswEOz1ii0ByWQiqtNEbpJOnlRK5VE4IHUUOKJAhgAtauJ0afKA/CB/SJ+n+CU5gJKtsTzkkHfAYfcOuxsqQH2jzAZiiR0aPGCOp5+/5fDDfDECKnJoqeEERWdgsLiFSL6K2WxsZDSV7ziZzTjgWo4SjEP5EhGE30qiRp7Wdpjgs3Kx1WXh7qhwTOhxdlKOnKa6pT2+NA21syRW/OfGvndDLz8gFEenXeSMb6DRWwmRvdoQZqIlOhyt7wkQFRku6W3MwdZpLJCMtbyCE3rSMVxvMZn4w37k7MgQpXFtDQfNb4YSuuTF7JjmypIFMZDD068/jBqoefPfX7QH3N+V1sVbcp/S0zjp6RHZEfWetkquQ4vUq9xBDRx0pngLIm3LLddcA92wUuYmoFldH+CiZGyiKX/9wD4LzUVTnI946oE4Y+IXpMswdLIJRnGt8j5ZnT0i2vpgOfEdnlzj/ZKVRRA5q4hrl2BhDXxp7FRZxXvVBB+13kfEF3vkUKzYP6DKEu7XV1YI1Gm9Y4G6V6K9P3vgbYkH+fm65lz5ASuv+ce66vaGT6+QQAxj+an6C8E7U9TVZpiZ0xedLwYbVB7ub8CMTVnxqlYPBJ17MN3F+UDn++M+hAeoKK2LlGFS+pa6tiOQfGZh9x1Kpzl/BOOFW7rmeEReGy725YvbMOazWfiGU7+7hmI75Rf+0nnQYPQf"
end Triangle
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 2446 "3ZZNTsMwEIX3OcUsQaAqE/+mEmsuAOuINqZECXHlBglO0y1cqydhSmKopcpBXVqaxZPyNJ75JPtleDHWmVfYMPmeV7aFJTy45qnfdGbxuN0axwpgEopSQA56tMHyLoM/23PjdkO16uy6havVB9Rm3dTm+l/atseG2XAyhY5Poacp9DjFvWvqxc/Z1c6+9TUc9p9Uv0fcwjl52H+d/3AqqTvMmeCmNa43HTW8bHcd7I4yvjzKY43ONPZHGQBgRRwAKWSTMw0ArAgAcBEHwIUHQCoJAFwEAMTM/RfaAxCJPAEifAMUxgEo9ABIJQFAYRgAfCYBuAdAKo0Q4AGAUsUBlMoDIJUEgFKFMYgzvyJkAKrJm0gSYp59Aw=="
end GF
open GF in
def gf36 :=
  g36x0 ++ g36x8 ++ g36x16 ++ g36x32 ++ g36x45 ++ g36x58 ++ g36x71 ++ g36x84 ++ g36x97 ++ g36x110
set_option maxRecDepth 8192 in
theorem gf36_len : gf36.length = 240 := by decide +kernel
open GF in
proof_archive 571 "fdDBDoIwDAbgu0/Ro8aEMMY2IPEt9GwGVCAikIUYeHsrOjIS3a1p+/2Hf6yxN/iA6sbltb9DBmfT6K5qMbgMAxoeAZcQpQJCYFG4/EF2gnzeAdT6iVAzFr43FZcTjRSyXlJlD6mifaApsSs/Yp/PUGLRlAjHO5oO28Pqkti6JHYd5fmYYpYp5jKK8zGRWCYSl1Gcj8XCsli4jOJ8jAr9Mh65jOJ8jMm1Y+kyivM2uRa56V/+QTjpYlz+w02BP99f"
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 3029 "3ZbBasMwDEDv+QodNzaKrcROXNh5P7Cdw9p4XUgWFzeD7Wt63X6rXzKna5zGFDR6NOQg8EORH5Lt/k0bq99hw7H4ZKVpYAlPtn7pNq1ePG+32qYIbg1QMWCQn0BYPiQwga+13fXlqjXrBm5WX1DpdV3p23/FpjlmTPrzSnKikhy4OpF/pTzaulocCyh35qOr4LD/dp//zz1cCg/7n8sL56HLDhQEd422nW5dwisF5HMBKAkDKAGzkY3EAcq5BEE1pHAe0pGNRIIIRyGlZiEFZCMbyzSkcwmKkqAmCSoWCSqQwDllwRHApacj8eB2EohARYlABTz3dCwiUAUiMuqacIQ/Ioc4EhFZcFNwSXaEVNNoyGg6QoYdUQhKRCH8UTnEkYgoRPCAYpQIR/gzYogjeUMxkfwC"
end GF
open GF in
def gf128 :=
  g128x0 ++ g128x7 ++ g128x26 ++ g128x50 ++ g128x73 ++ g128x93 ++ g128x113 ++ g128x129 ++ g128x146 ++ g128x169 ++ g128x185 ++ g128x205
set_option maxRecDepth 8192 in
theorem gf128_len : gf128.length = 444 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 711 "fdLbCoMwDAbg+z1FLjcGUuOxwt5iux4eMhWdisjQt19EMBa23pWm358QOlXUj/SG8uVi/OwbSOA+1mlXtuQ8hoFGD4ErgFqBAkTcXkJyg2w5AVTph6BCFaw3JVdmPnPOXnJjKfGZS07KuV2xqXO2QEF5XRBcGxo7ai9CQy001Ee6plqpHwr1Q4NyqpXioSuaXTnVSl1PqOsZFO1dtUhtQs60wUhgZEBtd4HaXaCOLrI7lMWisVcOtM4pYxp/4N9GaU7zaQPmeD/ffwE="
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 2503 "3dVPS8MwHMbxe1/Fc3QoI3+bZuB5b0DPxa1xltZmZBX01eyqb2uvxDC3uIZBxGOghx/kS5p+oO34Yqwzr9gwWb6T2nZY4MG1T8OmN/PH7dY4zuDXQBUHgTqFWNwX+A2fW7cb61Vv1x1uVh9ozLptzOxPs+2OOxbj5UlU4iQKVJ/Kn6MsXdvMjweod/ZtaHDYf/or3OcO18bD/uv6wuXod0cqwm1n3GB6v+E/AdQUgJUJAVaCqXObiQErpwiSJxAkDwh+zANB8ilClXorKwJOz20mCFX0PaCUJhR8AS5CnYmDf5IIQsgUhJDgJNS5QAgZQagkhJJgItS5QKgYQusUhNZgJNS5QGgd/TJpCsIXYDzUufw1qS6+AQ=="
end GF
open GF in
def gf256 :=
  g256x0 ++ g256x7 ++ g256x26 ++ g256x53 ++ g256x80 ++ g256x111 ++ g256x145 ++ g256x175 ++ g256x199 ++ g256x219
set_option maxRecDepth 8192 in
theorem gf256_len : gf256.length = 484 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 596 "fdFNCoMwEAXgfU8xy5aCmGgSFXqLdl38mapoVYIUvX1HBJNAm92QN9+DJHODo8Y31C8u5HPsIIO7bvOh7jF4TBPqiAMlwFQEIfCY75uQ3aBYTwBN/kFoOEu3k5qShWbqOSKWmohmioKceodqV+dihQrLtkK4dqgH7C+GKmGoEjbdWr00tmjsUmr1UsYMZcyhsZ8m4SGT0IHU6YMiOqCIbEiNPseleXZpOyr0OXUw5XyI/KNwyct5B8691M/9Lw=="
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 2493 "3ZVBTsMwEEX3OcVfgkBVMo5jXIl1LwDriDamRAlx5aYSnKZbuFZPglNS00RVjLq05MVIfhrPPGUy7ZvSRr1jzRP6iHNdYY4nU74061rNnjcbZRjB3kEQYoiew/wxwh/3Wpptmy9rvapws/xEoVZloW7/FevqmDFqzwsR04UIJLIHfytZmLKYHd/Pt3rXFDjsv+xxz9zjUnjYf1++OA9tdvgg3FXKNKq2Ca/sXwz7p2xaAGXd6dFAFFA2dMBp2gG3GsQJDcQBp9EcSM8gSDB2QkMZBTl0kCSeD8ECzkIXh6HBdjLykHKPh5SDHhwcioeUjzwI5vEgGIg5OBQPgo08SM+SsAAS5uBQPMjRnqDY85O0gPPQxYGsy1hGPw=="
end GF
open GF in
def gf512 :=
  g512x0 ++ g512x7 ++ g512x26 ++ g512x52 ++ g512x79 ++ g512x112 ++ g512x145 ++ g512x173 ++ g512x196 ++ g512x209
set_option maxRecDepth 8192 in
theorem gf512_len : gf512.length = 444 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 595 "fZHdDoIwDIXvfYpeakwIFOYCiW+h14afCgQFshADb29xCXWJ7q7Z6Xfank0NDYaeUN9VhLehgwwups37+kHBdRzJxAisgEYIARFtI2RnKJYdQJO/CBoM0/WlZmXmmm02KUpPm8Q1S0HOtn1lqX2xQEVlWxEcOzI9PQ6C6lhQHX+jq6sXTZSgiXJQdvWi9jqLfiIRlF19qJYUdOqA7OkDlYxUzkTtTwglW3SiVf55WvZ0PuRfqDTn5WSB0FnvZ/8b"
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 2493 "3ZVBasMwEEX3PsVftrQEeWRZVaDrXKBdmyZWU2PXDooD7Wmyba+Vk1ROHTU2wSpZCoQZ0EOaeWg87ZtujH7HWiTsg2VNiTmeTPFSrys9e95stOEEuwfJYD89h/ljhD/utTDbNltWzarEzfITuV4Vub79V9yUxxOj9jwROZ2IRKx68DeThSny2fH+bNvs6hyH/Zdd7pp7XAoP++/LG+ehPR0+CHelNrWu7IFX1i+H9VM6LYDSbvVoIAooHToQNO1AEEie0EAcCBr1gfI0ggLnJzSUVlBDB3HseQgWcBa6OAwNtpKRh0R4PCQC9ODgUDwkYuRBco8HyUHcwaF4kHzkQXmGhAUQcweH4kGN5gQxz0/SAs5DFwcyLpmKfgA="
end GF
open GF in
def gf540 :=
  g540x0 ++ g540x7 ++ g540x26 ++ g540x52 ++ g540x79 ++ g540x112 ++ g540x145 ++ g540x173 ++ g540x196 ++ g540x209
set_option maxRecDepth 8192 in
theorem gf540_len : gf540.length = 444 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 595 "fZHNCoNADITvfYocWwqyRreLQt+iPRd/UhWtyiJF374RwXSh3VvYyTcTZqeaBksvqJ46Vo+hhRRutsn6qqPgPo5kIwRWwChQgIjbIqRXyJcDQJ29CWpUyfpSsTLzzDa7FCaXXeKZpSBj277cqGO+QElFUxKcW7I9dSdBTSSoib7R1dWLxlrQWDsou3rREAUN0UHZ1YcaacEkDsiePlBLpHYSjb8hlG7RqVb784zc6XzIv1JpzoppA5Rz3s/9Dw=="
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 5411 "3ZhBTsMwEEX3PcUsQSCUmcSOXYk1F4B1RRtTopSmSosEp+kWrtWTMCmt01qVBrEcKYsv5ctxnsbfHm9eQ9uFN5gT2o9s0jYwhseufl7OF+HuabUKXU7A7yAvCDIoD0YY349gML7U3XozmS7aWQNX00+owqyuwvWfdNvsRxxtTmdSCjMpAf3B+TuVh66u7vYTmKzb92UFu+0XP/E7t3BJ7rbfl1+cSh4dJBPcNKFbhgUP+E8A5TkAsgIBsv1z8CphQPYcgiEBgqEIgaUOCIaSpeCkteAA6ejVshrcOQQvRZPPAO3RqwSCT0IRMykU2HGM6F7qwMB/knDAXOKAeSyHXisBgXkCgrwEgvwAgrUSEOQTEIWRQBQGbDRr4VCYhINBiYPBoSBYKwFhMAFhpRMkO7goolsLCJucI9GJFeEQXDRr4eDSgnBiVLqTqHRqotIlUUmZFJXs4INEdGvpLbIkKwlFEMggMLq1gMAUhNxrcpN1XBqkp9tM200qpH6T9htHdGsBUSQtJxmp52THsDSMlq6T/yS9hfHiNcywa/Ray0VMums4MSydieepXisB4czoBw=="
end GF
open GF in
def gf216 :=
  g216x0 ++ g216x7 ++ g216x26 ++ g216x52 ++ g216x78 ++ g216x90 ++ g216x106 ++ g216x113 ++ g216x129 ++ g216x145 ++ g216x151 ++ g216x167 ++ g216x181 ++ g216x189 ++ g216x205 ++ g216x215 ++ g216x226 ++ g216x242 ++ g216x258 ++ g216x269 ++ g216x285
set_option maxRecDepth 8192 in
theorem gf216_len : gf216.length = 598 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 1242 "hdPBasMwDAbg+55Cx41BsZXYjgt7i+080kZLSru0hDLat59CoLJgU24iyvc7EdZ1oPNE39B/oY+f5yNs4X06tGN/os3H5UJThcAdqGoEB5jz8iZs32B3fwIY2h+CAZswP+m5c+Oac6QVs7Ri5tam5dyxW9Tz7g4d7Q8dweuRppFOL0JDIzQ0inKqSflzH7RGRTnVpBiFYlSUU03qizH4oCinmtQV1Gnq7TH5RibMtaJujfqC+pLOqSaNSWhMmnqbhuLUoE/lVJPWMiauFQ0rp2IxJlRjmlNN6iuhvlIUV8bk5DZxrSinWjS7h8xOQWffpSRrk9TWcKLlguxMUCuTVjamWBj1h8FeF7lASe/2P4pu7f66ADWPv6/MLw=="
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 2457 "3ZZBTsMwEEX3OcUsQaDK8WScpBLrXgDWEW1MiRLiyk0lOE23cK2ehIHUUKMqrlhayuJL+RrPf/qOMjxrY/ULrCl7FZVpYQ73tnns152ePWw22qIEygAxAwH5aIP5XQK/tqfGbodq2ZlVC1fLN6j1qqn19UXatF8Dk+Fki3x6ixykGH3jGgvb1LPvw6ut2fU1HPbv/PyccQvn5GH/cf7FqeTpEDLBTattrzse+L/wuRdeBtJLjq+OzjjySx8A4TQAQgeAVRQACP36l4H+l8dryCKOC1B6+Qs1nb9Q7gPAKgoAhfIApCJAgA2Qls4bBwMO4kOQFIAgCdLUeSOBIMmHgKEmIDchc95IIOCfJlDgt4QNoJw1EgYkkk8="
end GF
open GF in
def gf54 :=
  g54x0 ++ g54x7 ++ g54x27 ++ g54x53 ++ g54x79 ++ g54x86 ++ g54x106 ++ g54x125 ++ g54x136 ++ g54x150
set_option maxRecDepth 8192 in
theorem gf54_len : gf54.length = 312 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 580 "fc7LCoMwEAXQfb9ili0FiUnGF/Qv2nXxMVXRqogU/ftOLWoEyS5k7rkzQ0FtT2/IX6ifbQUR3PsybvKanEfXUa8koAalNAhw0ZtzEN0gmU4ARfwhKFwUv58c9chPLtkmylsnyuOJE3Nnk/3NOZkgo7TMCK4V9Q3Vl01KXKXEneROqxTbTrHfyZ02Gaww2Dth3+iHi/ND0wV2hmphqEzGdTYm/YVJ32RcZz1yvdFEXHaMaIzTYc6L3W2H8S8="
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 2457 "3ZRNTsMwEEb3OcW3BIEq/yR2XIk1F4B1RBtTooS4coMEp+kWrtWTYEhS6qiKK5aWshgpT2N/TzPuXrSx+hUbQd5JYWos8WCrp3bT6MXjdqstZxAEnBIQyB7D8i7BH/Zc2V1XrBqzrnG1+kCp11Wpry+qTf3TMOlObiHnbyFBRc/117i3Vbn4PbzYmbe2xGH/6b7jGbc4Vx72X+d/nJauO0IQbmptW924hv8LL73wjM+nZxxMDmQc+Rn3BGSBIcycAzWQcQjIJuOvAvOvhjV0RRwLoLz8uZjPnwswOpBxCMiFJ4CSwAvoAKgRjUOBC+I7oIEpcAAYGdlIJNDJIPCQBC6ciJGNRAKfSEhD25DKo4Q0lnVIZfIN"
end GF
open GF in
def gf60 :=
  g60x0 ++ g60x7 ++ g60x23 ++ g60x50 ++ g60x79 ++ g60x86 ++ g60x107 ++ g60x116 ++ g60x136 ++ g60x147
set_option maxRecDepth 8192 in
theorem gf60_len : gf60.length = 316 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 580 "fc5NCoMwEAXgfU8xy5aCTEyNP9BbtOsSdapSqxKk6O07tagRJLuQme/N60tqDb2heCp8tC9I4GYq3RQ1efeuIyN9UAhSICCIIJr2ILlCOh4ASv0hKMUl/P0UCgd+csg6kWqZSMUTT3Nmk//NMR0hp6zKCc4vMg3Vp1WKVYqt5EynxLUNhhsp3DJaTkbbi+juGsazC2PbRe5zAc4sQJtxnIv5cma+tBnHOUsuHW3EYfuIBp310/622+76Fw=="
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 2458 "3ZRNTsMwEEb3OcW3BIGq+DdOJda9AKwj2pgSJcSVm0pwmm7hWj0JhtRQoyquWFryYiQ/jed7mmR41sbqF6wlf80r02KOe9s89utOzx42G20ZheRgTCJHMWKY32X4xZ4aux2qZWdWLa6Wb6j1qqn19UW1ab8aZsPJFMX0FAVoPnLjGAvb1LPvx6ut2fU1Dvt3d37euMW58rD/OH9xWrruiEG4abXtdeca/i98EYSnkfTUxZdHMo38NBQg2LQAwbwAVyUhQLBw/cvI/pcoj2AiH0AZ5FdqOr9S/gfgqiQEKBUIIHnEgANAmGfTcOCChBIoiUigBKTwbCISKAklsNgmMLcJ0rOJSGB/NkHwiATBQbhnE5EgePYJ"
end GF
open GF in
def gf64 :=
  g64x0 ++ g64x7 ++ g64x27 ++ g64x53 ++ g64x79 ++ g64x88 ++ g64x108 ++ g64x121 ++ g64x138 ++ g64x154
set_option maxRecDepth 8192 in
theorem gf64_len : gf64.length = 336 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 580 "fc5BCoMwEAXQfU8xy5aCxESTKPQW7bpEnarUqogUvX0Hi5qAZBcy//2ZscJuwA+ULxk9uzekcB9q05YNBo++x0FwkBEIIYFBKPWSg/QG2XwCqMwXoQrj5aeU0URPKtknQm8ToWkSGOpsi785ZzMUmNcFwvWNQ4vNZZc83CQPHUmdXsn2nczdSZ0+qTeoXcf8G1WyOpXYTvtZLFYWC5tRnY9xtTKubEZ13iO3G21EZccIJ5OPS545tx3Gfw=="
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 2455 "3ZRBTsMwEEX3OcVfgkBVPDW2U4k1F4B1RBtTooS4coMEp+kWrtWT4JIYalTFFUtLXozkp/HM04z7Z22sfsF6Tm95aRoscG/rx27d6tnDZqPtnHA4IkcOOWBY3Gb4xZ5qu+3LZWtWDS6W76j0qq705VmxaQ4Js/6oCjldhQQbypBDGXe2rmbfj5db89pV2O8+3Pl54xqnwv3u8/TFceiyIwbhqtG2061L+L/mZdA88enuiYNoJNPon3gggItpAVyAbkYyDQFchOPPIvPPwNRIJrIBLBCgimkBqvACXJSEAFUEAlge+QIdgMKjaShwjYQOWOQfcADIo4k4YOKPAxVzoKA8mooDFTqg2ByQ8LtAqcwBiewL"
end GF
open GF in
def gf32 :=
  g32x0 ++ g32x7 ++ g32x24 ++ g32x46 ++ g32x71 ++ g32x89 ++ g32x107 ++ g32x116 ++ g32x118 ++ g32x126
set_option maxRecDepth 8192 in
theorem gf32_len : gf32.length = 270 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
proof_archive 580 "fdDJCoMwEAbge59iji0FyVY36Fu05+IyVdGqBCn69h0tRgMSyCFk5vuTyVBip/EDxVuKV1dDDA9dJW3RoPfse9RSwLx8Bgy4vC19EN8hnU4AZfJFKLnw55NCipG2FLJVeGgqPKSKl1Bmm//NOZ0gx6zKEa416haby05umdy3JGU6JQuMZIEt3XeG0QrDyHKU6HIBX13A947yXEyZCZU1IMW5mFArE2rPlHs48ynWl1DYMcIxyYaln1lvO2z/AQ=="
namespace GF
open Cyclic
set_option maxRecDepth 8192
proof_archive 1158 "3VLBCoJAFLz7FXMsCtHXsitC536gzpK6mWhubAb1NV3rt/ySNKUUQqOjsLADb5g3M7x8L5WWB0Q2v1ieSuBireNtFqXS3ByPUi8INgeRAwuipsFdGvjQdrE+5Z6fqiDBxL8ilEEcyulPWCWVoJG3XIh+FwJ2bUPUNlY6Ds3Xcu+kzlmI4nYv33vHHN9gcXt8H7RhqY4hEmaJ1JlMS8H/wotOeGL96YnBdhrmOPIT6xTAqL8ARuXXMMdRAKNOAXzgAjirjqBmjqMAzown"
end GF
open GF in
def gf16 :=
  g16x0 ++ g16x7 ++ g16x24 ++ g16x42 ++ g16x64
set_option maxRecDepth 8192 in
theorem gf16_len : gf16.length = 176 := by decide +kernel
open GF in
set_option maxRecDepth 8192 in
theorem gf16_ok : Triangle.Upper32 16 228 0 88 gf16 := by
  have h64 := g16x64_ok
  have h42 := g16x42_ok.append h64 (by decide +kernel)
  have h24 := g16x24_ok.append h42 (by decide +kernel)
  have h7 := g16x7_ok.append h24 (by decide +kernel)
  exact g16x0_ok.append h7 (by decide +kernel)
end ShrincsGolfCandidate.Match.Pair
