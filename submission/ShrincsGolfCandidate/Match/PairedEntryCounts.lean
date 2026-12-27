import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.PairedCard
import ShrincsGolfCandidate.Match.PairedGrossInvoice
import ShrincsGolfCandidate.Match.PairedOpening5
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Average the common second target before separating the two rank prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
proof_archive 2248 "tVXBbts4EL3nK6Y3sTAEK2h7MOAu2iJGCrRAgDSXBIZAR5TFliIlkrKUnIsCvRUL7LmXPWx/y1+yQ1KWLW/abQ+1YYMzmhnOvHmayVgOlq4Eg6iGGWw//kUgusbTZcGYJXh4wzcsPufrIr6q4nfedDaHvJHQwXsQMH9+AhC9lhvFb1m8oMbGr6jO4pJyCTVckzhvhIDt13+6yXT79ZtzOsnw2orevbDfuTaq8HyhKkxgjuEXvGNZvKGiP9lWQRTSxhuc9dT7JP7/lJATWzClWQmGliwtVAXROUbUTFDLlYQEKKzQuEPlAvNMnqHQ9kIN209/DuoZ3g/gQ7yZzZ8Q79tBC/OxcuWVCM3qDj1oVYk7YHVDBUoF3TA4cw/xfqbhHO07X0/4jxycHKF0SXDidATddAs3plAtSIsOY5c5TPEmMLys4Eba5RKohTN0Yh29dacRApJ19jsQZLseX9Ky8oAmu6Kd16XFjL1xhncealaowYoGhM8hixP8ncbJcPmtKksl01zpEqKrodMGLJ5fKiVQwDRQeEv1BwM1yguUXhVUr5kTQybUvsOWJxAJRnO4AkOGI7Jl4UqBBRWGISpTmHsfgKZkVGKHjqtzaGeBuOFTKe0xwcB9qY8PdLYv9vFgj4yE6AgdMtasnCaktOOEa+f20xeHGKaSpKye+AzTSqts6QxYziUSpY6tptJAFB7fKmmweztCpiQ2d2UJf6R7l8FwrftXE7nkDXbU+wUIO+fe1/prwO8qRehlrkQGztTLjqcUlMSX4sYInrFUab7mcgmN4XL9KFyEkED0cjZ3pT5NTh1TvC03PofwqnWkzy3KMIINTSN7yXrJoZDCvcPhwAyi6eSeDAEeMLKD0XF1Bx08m4R8XdMEs+B7HJ3VDd/EVGvVXmBHvegOL5wm9K8eMsMrh8Ez0ri6Q4cxOHZ0k+rCuIe7y0OvmYsO7GEGHdOhHejggrxXXNoJ7GOVjUixG4X9QYj7UQg/lXBntAgUhG0wjK/JPY4wyLUqQedi4jnguL4/5A7SlMqQci6GcVFRno33gBtZxqIpkgRf3iu4oFzjBkCdtj9eOyrPmQ6tjoqHJt/hFPqZMRO1VHzwPLLwbJQIOXoPtp///k0jqN+aYeupqulL+s8wIqOpczCGl8Ny6nuvpEIVMkIryMZTqt8bxXJYK44pgnnCqDyVSkq2RkWOrcBWITD9tt9TekoeSC40xUUJIXqA+nrTlWpkZtDff0mc/N9zcvIv"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Bound the common second target by its two separate second moments.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
proof_archive 1985 "xVTLbtNAFN33K+7SU0wgEQgpIqAkKiIqsCndtEpHE3sSj7BnHHucxEJILKoKdggJIbHmH9jDn+RLuDMe5+G2C7qhUur79plzj0dHXGU8AbbgGZtxGuTwfgRdeFum/AOcvxBSowWjMXgrKGGKqRGsr77C+vIHAS8ygfWnjyB8eAjrzz+xQhDoHgD+eUXCmcT6aSFBQO8ZrPBxiGPMf1t4AR3TZctvazA1rvzwhpJyv6Tbg0mJ82KuoY8p9PeGuNSgSpU3pIbbrh2smIyQJDgCb2lJ+PMdRvVJAZuWrTZWmmcH7jV8Q0zfRQauYuD8vvVr2ACFnKo4xPAAhjYQC8kyoSNQMi7hPCliKpWUfAZePt+YKzeutOPu26fxTbxDSM3wbjcuD2uIM7BoXB/y2OCxTNNESQVHmMiWcF6FWBj6TSvNVEhxOB542AzhUZqhAfR9C8ngCVSSbBc7IGNgGo4xHURMzjjUmWEtl02kjwfc9DmM+dwco0Ha8fhAO6WnTGQ8pPm8YBkH7wyXeRJxrg0PaGc8ZlooCW1gMMHgqVH45Te0ctBoD5SKGwr3XokFb52wJI05zAEpNeoMUZ2OdoBUZXbqKeR2cojItzGNsUkVY2Vf44wz8FKVFg6LJ/lKn2imedVMyP6nY9//UsyiVq55al/SwcrdEQwPsBmOX5JDdq1TX+uc7HfWSjVc73dTPgdvUkLIAxFypMprd/ECgfZj0lqwGJ5C+xHx79BjFhqwOLCYqVUANTh2Li2vQTDZjVh6yWYXXr2df2Db9lDT80KseNiSxqPEIepVeAIlZ1k/w0+L4ip//yJOINQmNqJA/iqlsoRT8y6IIByTjUJzPKtRqFkIym++I8Bafh5D8zXL3uUwJ3si7t5REL3bBHFz57bsNG1lnIXgaTax8j9Duh5A5+JJ539opbpWQrHAanPVUCEX/vrqS32dYSTDgdpoKuNTId390tzRc+pwmw6W5yowHblIUnelWO78Sg34dmfppfKvcbMfKaTQeQXT4GpANS7+/DdMtwKWa5qq5dZRUzQNEKmyhMoiOfgL"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Apply the certified power-two opening rows to the common-target price.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.High
proof_archive 3394 "pVbBbuREEL3nK+o4JsbamUCQBoYVrBIF7S5CQDhkFaz2uD1uxu52utszmT2vENy4cOGyFyTgC7jzKfMlVHXbnrEzYTeLoozL3dXVr6peVVkqOVdlVVuWFBxSnkFdVVzD6BKmsH31awAjg9LnShUoXqH4Tc65RfkWEsghbdWmsyOAJ2ye84ilKybnHFWOk+P8OA1gDCO/tdAihUuYgEEL/s6d1lUAzuiRzbnSvPRQYn7zDmgQDDSuXIKBK2gVZm4H4JmasyLSao37OwgIjMDehwy9hGSDFnK24nCGt3m3SmbxYb5Ga4ccFRmKMxifAnom6ckLw+H0A7ywgTPUMV4lY/hL8ZuB1TXv7gd8xHNmuCFQzUm3/s/fYERZgZLFBl7swIR5KLKYjFw3V/rjpnnjt2xuTXtCs/UkVsvQv5mNpLfrt7jAAb7et9mEKNGKpWQF9/QaXrjchH3GuFQnG6ThXKToLIzG+HMuMGQfBtGKFfAJjDFoZ3TB4QD00fV8PrC1h5YwdZxwQL6jaF8ST0mgPGoSxihEQmrYvv6zwxrm29d/Bdcdc8nGfxUSQ/E500sDN30ie+I+EyseXYhFHhnLK8fgCfGyUlVdMCuUBIbnKrb5zMIN0XP78+8YqFueujB5ya5Vy679SuhZgUfBYGE8XJgMF06C4E4hzDzmnV5cYL6BtSqFU+niq5YYmOmMomumM4rtcjqji/R0RgC6wAbOAx9wnWHoYrytqU9yvGGTu5xuDJEtkanLuJZiFWeq1tfALJw1egYB8DSmqIZdewk9oTTPhMSqT/FgwWN6qCyWSkq+iDUmw6IXhKxSRlixEnaDeXvkQj+aTLevfgu+/2gSBJHVTBqi0OMYze5x7rKKNEeM+ER41oRdxsIuY+GXzEZIbBtXar17URmKIWHCf0IrlS5jWZcd5SotsIKkfDfGeTcezruWB10SutMHinl6p5TJE98l6pIz2UQbslpiomefQlkX7drI3LRijBh8wCTpxcGRvDPGCqYXvB8Le9/o2MDLO6PM29dK2X713MJoc/wycPrvdRPG4s6GBobfCbqs/KCQUymMqElp3sRwjEWUtJHvFx/2sb2FBPNyPKxPeH+ggtX/0x9DW8nQFvs/tiZDWxPS6+ucDHVO+l0Cs7Fs2jn28FFOL2OkwRIj0be0HFpa7g2+WmaqSIftxm3NlVxoGDuZVRWWXCYKizXuNtyykFYrEBC7N4cLTecg9m2zQiwoa9g4bC78hFQlX3TdjE/oFMco9DuV3zzxmyeHNk2dDL31pTfIy85f78ic6ZS6Ej17juTioZ74eit5GfvoRGXlhhmtUNeEOMS7O4ujnibeF0STj304cOa1ftVvHgGre1WSO10cDrfxGlZHbSraCnOF7gbKflFfoGwsk6mQC+xUl/AVExoLGtc0VvQXcqWwXUbn2FujJxhT/IRDXlJLi1SWcd3MnUNl2+skvoaZ/XatqFEWnNF3HA20RiQwa1YsXfuwcNoDEpBFOKevEKSBI0IzsQ/McjTpepo39IY5TqXcmIK3KPoHTPx2TFYMv3Cv4AIph3iaqdf2ZeqbsZtI2J8fxx39n5KZOatwT6U10pDMaJrINzXTHO3l3j9C0A602P8dWvJZ2n1t0VlGc6m3ZtFJ96mgEktpRrIXoQ7nYYoMJkRNl84bHnofcPaQSuip97TZ2/74CxS7sfX06F8="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use full child probabilities for a large active population.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.High
proof_archive 1441 "lVNNb9NAEL3nV8zRq1pWHb6kiAoBbVRUQEiQS6pirb3reOlm19ldJ829QuLGhQuXXjjA38ovYcZOUpJWQpVlebwfM2/eeyNkCY0peF1LAdEYBvCxkjIwiAxUIPB/df2DweCoBzCqE+H4wkP0Vs1lcqomVVKp4CFlkD6FCPdzXlxCClHguZaY46A6EAzGjHIxMHBITy9U0jo53RbO7OVu7dGmbuQxemWtxpBj+I67Sw8zBIR4AG5x+CBrGIGHPpWvbd1oHpQ1wPFmzZcvA8wIx+rbLxiqKymSOdfrKCxsmw0g2lIx3k2CsA9gZyFleyf6+wuPGPEG+RKTV3wu4YR+W8i35zJtuQCOR9wCzttNWomHyiS+mWaNUfOstI27AB7gZJNKUyrku3RSEntd51G+BCELJSRSFaUDTALpE9a2+hzSx+wOM51OxMwagS+4RkGIznhDRnxyQbuyVAY1FQhIy4w+tsyMNUZOMocaBERFCGrrVVBzFZaI4rBlPOoPVtc/2ednfcaS4LjxmZzBiwzTejWtwRq9hHPsx0nsHb/YdvDxVqh4K1T8noek4D5ktV3c/tgSw5gw4UtojXXTzDRTAl7qreMCV/qO204x9oEbocwEuRjBB64clsM1FyB6Y+ZWFTIZYqHkNXcimXIklkhLbFlKx1r3RBWmcXJNbooGyFv/hq2DO8/y8GlhyaRa8pKEY9uQwCy47uQM8HQHCKOMMOTay3aMkNe1a+/x88OcvM4DD3H0xg41V1TjFCccMa/V7aRtnXpGNxBKVjsrmiK0NxxZbNZwJ/Fq1bVLxRzynBkDWffct9TbmVPSctzeJzfvrwaUAM/bPJBgq5vflY4rFxexWN38IVxfLPYgoNqAPUat/uk43ycrR92O4D90dhSBncrJZq6PqWa8+vod/Kwd5DPckFcc6cBRwjHyM5opP0O6ok7ErmXW+ws="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Take the common first leaf at zero and use one table for both continuations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.High
proof_archive 2445 "nVXNbts4EL7nKWZvYmIIdtDNwYC72BYJcugCBdIih8AQKIuytJVIiaQsOac9LIr2tligb9An85PsDCnLVuJt0UKwwRnO7zfDGR7HWmzgHY8LAfMFvK9Cdz5LRAqmSdO8g+Ae5l6CQVDh+a2qGAnf5J1Iwg0v+pNtFQmjzNRJztz/JWPO2l1TVUpbA0GNNnZ/f8FbAxbPr5Qq2MjNfHEGsPv0F5TI+4PrDwbqCRSCb4SBqxdAeiV+N7wwAnafv+5jJe+qagpucyWh9J6N5dqO0+hgCxkk+0Ccv9d8lYmQJxsuVwJFLrYX2UXCYNrfODOX6MIpO8trIYVWjRkbl89MI6yJ5i3Kvck3IrzN11mY5YgFAjW7ggDvY776gK7uSZeBxCN+zsnKfD92XwCtFObp0+3DRLlz2HO2yCPzZzYTSosSDC9FlKkKgls0p0WP2ww4xM7THC0jfYVE2xM17D7+O7Dn6BzAmXgzX7wgtDh6aWExZsaOiU0Tb1GDV1WxBVE3vEAqw7LCNV2if6HhFuU711f+P0gbCTksXlIQOSMeQzXdwoPJVAvSosJspLIgl1sweVnBg7TLJXAL16gkOr6i0wgBKTr7PxAQzK5md7ys8I3UVDKfNGndWYzY5Zygz2NOTBVaHBC+hSSc4e8ynA3OV6oslYxSpUvsgdOvAsM4vAGkb5B6nXG9FkT6SLh9h09vikBx7Nz3YNhwtAxuKJX+qVBXLZwOQFMKLvuOPM6O0MZsXvZiAPRsCRM03Kd6fsSzfbLngzy2Iz6CMTpszImJ40Pa9wSVc/fxH0IMQ5lGop64CKNKq2RJAiLNJTZKHVrNJT4Kf71S0mD19g0ZsdBsyxJ+iw4qg+Bau+w66iUnsG+9H4CwI/U+1x8Dfp8pQi9TVSRAoo6mPuWgJD6KB1PkiYiUzte5XEJjcrn+xTtCSCB4NV9Qqr/OLqlTnGxuXAz+qXWsjy1I0IL1RWMHyjqKUIjgkXA4EoNgOnlkg4ETQnYQeprdUQWvJz5eKlohLLgaB9d1k29CrrVq32JFHUmH34nj61cPkaHLYfCMOJS3rzAax4puIp0Zutw797UWZB3E6Q562g7t0A5k5E+VSzuBg62yKSKsRma/YeJxZMJNJVwhLQKFY2E0viaPOMIg1aoEnRYT1wPU68cHhDTi0oecFsO4qHiejFcBjaxhr9ZuLd778gXZiWl2alrQNmWHM7ZtMNqz7EkT47L92fnhDD4dIORzP0FOb/Fno4SNZsbREF0Oq6WvnJIKWVhPrSAZz5h+6mfLYSlQnQvhyq3SSCopxRoZqVsNz4PwMJO0F+2R6POKYtXIxGDjuo/h7P/OPTv7Dw=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Price an equal first leaf by the two individual second moments.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.High
proof_archive 2517 "vVbNbtQwEL73KeYYlyhsl1KkFQEBasWBcimwB9Ra3sTZjZrYu7az7d4REjfOnHkH7jxKn4QZ56fNblWqtnBodzKx5+f7Po+TygzsohJGQjCGEXwQk0IyCCzar7Uu0BRoHgpzamHBYBRvAbzLlzJ6m09nkXVyDnu7YGEIAwjmel4VwuVagaAgVZbl5zBmW24mtZFlk4ordctsGPTi28+2wjHmwfcxTFZYhTmDz/WLsF8QlwsIJitIZZKnEoMEg9FBrmDnKYuWooDnsLPLjjGCPBeJg6qUQnGllZJTyCoFHOIXUFZF6wvsojU5VniQn8s0UrSOb3RGqW/VGaaHfl/xrXH9OI+MFCkCC49hePJs+ECYhL6ou2xM8yUu5ARarpbhxdfvDazkMRjLEd5GZrmSzZtEq6nxeKeE90velE87hLU6oR02L+egVbHCtryYwhp9zNxY7kyHDR70W6nc2boPKmKtLnrEv/C9cFEirONzfXb5oDM0KavSpuSqKtfJnehKpXfml4TcVQ9d9X4hYCQnjMOlPbJhwNYcO+uO4brjCWOdHmZiKWGfHj2rl+t4oVFAol1S+CU6EUVk9BnXpyiyUby3Sx2OYos/p6OYMplRTCV1gkA7ypUBkyEEHFONGxp9PkqCPKnIViVHapY805U5BuFgv6dWJCn0AIT74RuRzGQk0qVQibxGfvhvQ4BQb/Ihhlh+o+SuIYryiXr0LTmyqClDxqDuofA9XJFpQGopJAkGpdFMgFrMiBcVNdc2d/kyd6tuUgXD0cWXHwzPJGORM0JZyu3FfUXLG4K9TtU3iLQV8k1iLbS28l+JdSqVNLqym3qFR3BfvXoxIjSZkZKk2MzBv06h9Tk53pBYW/Z/Y/nh2AWSZ8dxossSD3Fi+wTP0DayQWAHsZ141l3He8104CcwBP6MHolyXkhY0Dlop3FDM2DvxsfyFAwwYArbV50OnRPvbO/6HgmBkufuyAkn682MsZMhIdgk6Elu+/LRYdBWElevgHvd9jgLEp+Xew45ZTgUDudGGqHsjJhKD+h6z6zn8h2z9hx019dt26+3+C+M/ndEXVhcl+XvxlcGPz04wvL7F2soW780sW0vcFHiNxXmghmkx2zrDw=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The large and empty cases after the two direct classes have been identified.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
proof_archive 2051 "5VTNTttAEL73KeZoq1YUKOWAGiGQQEiUU5E4VGg1a29ig73reNdAqp6r9tY3oIce6BP03kfJk/Rb2wnBoYdWVKrU5DKZ3++b+TYuVaZSBcVWmEsKzmiHTlnmKqTgCPabuixN5SxNyZKjs/AZ4ROkCFUqZ5cZTRvEJJG/B2dpyrpzMwKjVYekIbL2H2bJfhb7rJ1mDLvTa0NDCsYcK9reIhve2w52rvhK2SbifwMGHXJuFWqGNP/0telCdJjdqGRwxXlnOXQNYktnFPQHB2t4H2Rs9h0vQoAdkZxhVKXGmVZI4CxB7yNKw4GrWFsK2rmVMU6UVQYCgnaF32UKAnTsW8RcImaSOnYAZ4rCaNFgTFtygZ3WXCmhNYrxfcTT3qbzSlNrD8MSh2tOh4Mh20jHmab57Z2IRBRHyfz2m8dywi5OAfjCgFBCqSd3TW9bFkWd+9RoL9o/x4noGFF1w7G3XKemidKqMvX/pqkF7XVl0fM+6q4PPY3CdsVfFVNuDDbQE9PC+Wdi6iQUcZIIj3Dt6UXzD5/JTnsay5UwY2GnAoadgm33tlrc4VKB2mj1D6mvHXLZ77euC3pFG9toytIq7dbzR16FH+/6VaMnVPij2h7ei3D5T/AOYj//LVn2lbiIHkCl4HrC1SUOA4wX+LVvTA4zjR9uIV7QDdK8H9no1rfTva5WqZh2geCoJfE6u1KDo2ySDlRRuhkFckaJirNEoVuAFLCGBF6GzQbQb2vlra7mbmJZXzwQIAQUT5XLMp/1NSq8oxrnflMxW6y+O+515lJifi8lQj++N5s9wD2QwM0oU6gJh5Hfs8Df7vIpgFhWlEy1zfSk8SyrpX+OcrUahaK51K+qfwI="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Collect the two rank profiles and the common suffix population.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape full shape price)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt asLeaf point nextVisit arm
    applyPrice apply_point)
def seen (a : Marks q) (w : Fin q → Leaf) : Live.ScoredOpening.Collect.Seen := fun x =>
  ((Live.group a).filter fun i => w i = x).card
def frame (a b : Marks q) (w : Fin q → Leaf) : Frame :=
  (0,(shape (r:=1) a w,shape (r:=1) b w),seen a w,population (hop (L:=4) 1 a 0 w))
theorem same_group (h : relation 1 a b) : Live.group a = Live.group b := by
  apply filter_congr
  intro i _
  specialize h i
  unfold aligned at h
  omega
theorem seen_size (a : Marks q) (w : Fin q → Leaf) : ∑ i, seen a w i =
    population a 0 + population a 1 := by
  rw [← Live.group_size]
  simp only [seen,card_filter]
  rw [sum_comm]
  simp
theorem seen_eq (a : Marks q) (w : Fin q → Leaf) :
    mask (seen a w) = full (r:=1) a (Live.origin 1) w := by
  unfold mask full
  apply filter_congr
  intro j _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  have hx' : x < 16 := mem_range.mp (mem_filter.mp hx).1
  have E : ∀ i, w i = Fin.ofNat 16 x ↔ (w i).val = x := fun i => by
    rw [Fin.ext_iff,Fin.val_ofNat,Nat.mod_eq_of_lt hx']
  simp only [seen,card_pos,Finset.Nonempty,mem_filter,Live.group,mem_univ,true_and,E]
theorem frame_sum (a b : Marks q) (w : Fin q → Leaf) :
    (∏ i, nextVisit (a i) (b i) (w i)) = point (frame a b w) := by
  unfold nextVisit point
  rw [AddMonoidAlgebra.prod_single, prod_const_one]
  congr 1
  simp only [Prod.fst_sum,Prod.snd_sum,frame,Prod.ext_iff,sum_const_zero,true_and]
  refine ⟨⟨Live.ScoredOpening.Collect.arms (r:=1) a w w (fun _ => rfl),
    Live.ScoredOpening.Collect.arms (r:=1) b w w (fun _ => rfl)⟩,?_,?_⟩
  · funext j
    simp only [Finset.sum_apply,seen,Live.group,filter_filter,card_filter,ite_apply,unitAt,
      Pi.zero_apply,ite_and]
  · funext c
    simp only [Finset.sum_apply,unitAt,population,card_filter]
    rfl
theorem draw_frame (a b : Marks q) (f : Frame → ℚ) :
    applyPrice f (∏ i, Live.ScoredOpening.Collect.step (a i) (b i)) / (16:ℚ)^q =
      umean (Fin q → Leaf) (fun w => f (frame a b w)) := by
  unfold Live.ScoredOpening.Collect.step
  rw [Fintype.prod_sum (κ := fun _ : Fin q => Leaf)]
  simp only [frame_sum,map_sum,apply_point,umean]
  simp [Leaf]
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Compute the two first-leaf prices conditional on their common visitor histogram.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape full shape)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt asLeaf point arm applyPrice apply_point)
open Matched (seen same_group seen_size seen_eq)
proof_archive 2691 "pVbNbuM2EL7nKeYoBYIgB9se3LqLbJGcHHSBdLGHRSBQFmUxkUiFpOLIx+2iSE/FLtDzXnpon6D3PoqfpMM/W0ncZNHCgUNy/r4Zzjd0SSuoJGkpRAQKmMIZkVcKrmOIVrg7ZRyuYfPzJ5hTUsXmxCpPZwcAUZZEqiYd2srpLIuBwCq5d1DAKk4UpdyKOtH1DdFMcIhq0UE0n85exJChMEPF+KBEMB1hXENEofLhUSMacB0AnFPJqHIIOmGVEQeRLVAYEvO/giFOWIX7zS+/wwR0jQB6zvSxhgFooyhkid9HZ5TwFJ1kqJ7BkN6QxiNRmnYPgExnsLn7CAFO4tEaneEAwwhJW1fOXPXtF5YU88Babu5+BRYcoiFD9cJ+r/A7hllI1t0WsbU1gIoBHfS8Ek3pra0iHsoVvDsuyzPBBSuPmyUtJEk7KcpcMb5sKEYzm4XgSueC0wu0wc1SwgRXirUdCN4M8O41qqUVKmFSid0oXtqNBeOO6K3OWVUleOxdrqkUiZY9zQkvjXNJK8bxVj7/gX9zdkPT8wWWrPyhoxwRpd+LpqELneIlqlFP4Seqeg45zL4DWTVxYkv2hQ6KPQ42n/9MXub4hwv09fdfgGJMAC6t51HqeFuK6tQkRbquGWw3Jzb0Uoq+SyrWaCpz9y9ZEFmGNdPU27hec6gBXrPUVMbLrJYrzw7G4lkY3uWOUuPQF9YcE7V9LAm/OqXIyTfYfZsPv2FLIX3glRANLlvXkujdy7jhmCFx7Di2p8ydZAsKb0ABK0OZo2KAki5YiXYt8MBltLKxFehdzLe4/JEUDd0XvwtDxscP8L9+gfFa6NKjdJJO4HAs0FvBEQpUX1XsFt7aI/zsmEkWNG+R8P9Si5rgOoNvYTSpcDY9Sdze+dsJzeqryREamXC2Sm6+wcw3QABuRFFL1BWC8DMyNoAejNQdy0WhkeCGPyypGfaukdh774RKsVlqglo1uaFwYvK7+8mMFJwlOD0yO7yMZdTS1jeKtWFxeuR4YAaGQZLT6ySgNL3U4OWcGntDorUZfo97wg85jIMc64S0xTMZmvEeWQMh2RLhZ8kqWccB6Bzd/YcaepOngMQOs63cdvacXKcaM1PwMofIOsFke3YDwbwlV/S8EVrBaWwN6S1ZaBcvd9PRVQHTtOjQfgcQ1nGqhrY9CHZzHy7aB9WU2D4UthMe84jgNd4vnYOEL0IZB8d7/NoOyp9jqW23LTcuzaOxhxwj2ta4lNTzYmKeIAfnCd7UxWNJ8QyjLv079+Dmw4E2Dv4XnQ4fGepnDe+9tluGBXXkl12at8YqhQfZnH7jeGV+FNgnA+rRW3ivHyPbX8dyuXn/HiJ8Dg7xTfCZu6sxOdYGnyv8WKChNiC3fYEgTNyTizjedqO7ZEU7Iomm4QdY9Go62zGuxE7TjrmjnQ695x9S2/8jVfMjbG2qtkesd+LMkqQe9+HBPw=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use each direct class once in the common second-target rank sum.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape full shape price)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt asLeaf point nextVisit arm
    applyPrice apply_point)
def rankFee (U : ℕ) (s : Bool) (m : Finset ℕ) (n : Shape) :=
  Live.ScoredOpening.price U s id (r:=1) (by decide) m n
def pairedFee (q U : ℕ) (s t : Bool) (Z : Sheet) (m : Finset ℕ) (p : Frame) :=
  rankFee U s m p.2.1.1 * rankFee U t m p.2.1.2 * payAt q Z p.2.2.2
theorem leaf_mean (U : ℕ) (s : Bool) (ha : 0 < population a 0) (w : Fin q → Leaf) :
    umean (Fin q → Fin 512) (leaf U s a 0 w) =
      rankFee U s (mask (seen a w)) (shape (r:=1) a w) := by
  obtain ⟨i,hi⟩ := card_pos.mp ha
  have E : ∃ i, a i = 0 := ⟨i,(mem_filter.mp hi).2⟩
  rw [seen_eq, rankFee]
  let F := fun z : Live.ScoredOpening.Marks q 1 => portion U s 1 a (Live.origin 1,w,z)
  have L : umean (Fin q → Fin 512) (leaf U s a 0 w) =
      umean (Live.ScoredOpening.Marks q 1) F := by
    refine Eq.trans ?_ (umean_equiv Opening.makeSlots F)
    exact umean_congr fun z => (leaf_eq U s a 0 w z).symm
  exact L.trans ((Live.ScoredOpening.rank_sum U s (r:=1) (by decide) a E (Live.origin 1)
    w id).trans (Live.ScoredOpening.shape_price U s id (r:=1) (by decide) a w))
theorem joint_mean (U : ℕ) (s t : Bool) (h : relation 1 a b)
    (ha : 0 < population a 0) (hb : 0 < population b 0) (w : Fin q → Leaf) :
    joint (leaf U s a 0 w) (leaf U t b 0 w) =
      rankFee U s (mask (seen a w)) (shape (r:=1) a w) *
      rankFee U t (mask (seen a w)) (shape (r:=1) b w) := by
  have E : seen a w = seen b w := by unfold seen; rw [same_group h]
  refine Eq.trans ?_ ((congrArg₂ (· * ·) (leaf_mean U s ha w)
    (leaf_mean U t hb w)).trans (by rw [E]))
  exact joint_separate (L:=4) (B:=Fin 512) (digit U s 1) (digit U t 1)
    (fun _ z => digit U s 1 (0,z)) (fun _ z => digit U t 1 (0,z)) 0 0 w h (by decide)
theorem fee_bound (Z : Sheet) (H : standing q U Paired.start (Invoice.Fast.Card.main q Z).offer)
    (h : relation 1 a b) (ha : 0 < population a 0) (hb : 0 < population b 0) (s t : Bool) :
    atTwo 1 (leaf U s) (leaf U t) (walk U s t 6 Paired.start) a b False 0 0 ≤
      umean (Fin q → Leaf) fun w => pairedFee q U s t Z (mask (seen a w)) (frame a b w) := by
  rw [atTwo]
  refine umean_mono fun w => ?_
  have nn : 0 ≤ joint (leaf U s a 0 w) (leaf U t b 0 w) := by
    refine umean_nonneg fun z => ?_
    rw [← leaf_eq,← leaf_eq]
    exact mul_nonneg (Live.portion_bounds _ _ _ _).1 (Live.portion_bounds _ _ _ _).1
  rw [false_and,← same_hop h]
  refine (mul_le_mul_of_nonneg_left ((H s t).full (fun _ => 0) (hop (L:=4) 1 a 0 w)) nn).trans_eq ?_
  rw [joint_mean U s t h ha hb w]
  rfl
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Factor the second-round draw into five population classes.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape full shape price)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt asLeaf point nextVisit arm
    applyPrice apply_point)
open Live.ScoredOpening.Collect (inverted inverted_point mask_bits second_left second_right
  second_other second_low second_far openStep endAt low far)
def factors (x y z h d : ℕ) :=
  Live.ScoredOpening.Collect.low ^ h * Live.ScoredOpening.Collect.far ^ d *
    openStep Live.ScoredOpening.Collect.U Live.ScoredOpening.Collect.leaf endAt ^ x *
    openStep Live.ScoredOpening.Collect.V Live.ScoredOpening.Collect.leaf endAt ^ y *
    openStep (fun _ => 1) Live.ScoredOpening.Collect.leaf endAt ^ z
theorem product (h : relation 1 a b) :
    (∏ i, Live.ScoredOpening.Collect.step (a i) (b i)) =
    factors (population a 0) (population b 0) (population a 1 - population b 0)
      (population a 2) (population a 3) := by
  let c := Live.ScoredOpening.Collect.step
  have E (i j : Fin 4) (p : aligned 1 i j) :
      c i j = (if i = 2 then c 2 2 else 1) * (if i = 3 then c 3 3 else 1) *
        (if i = 0 then c 0 1 else 1) * (if j = 0 then c 1 0 else 1) *
        (if i = 1 ∧ j = 1 then c 1 1 else 1) := by
    have H : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
        (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) := by unfold aligned at p; omega
    rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  have D : #{i | a i = 1 ∧ b i = 1} = population a 1 - population b 0 := by
    have H (i : Fin q) : a i = 1 ↔ b i = 0 ∨ (a i = 1 ∧ b i = 1) := by
      have := h i
      unfold aligned at this
      omega
    unfold Live.population
    have K : {i ∈ (univ : Finset (Fin q)) | a i = 1} = {i ∈ (univ : Finset (Fin q)) | b i = 0 ∨ (a i = 1 ∧ b i = 1)} :=
      filter_congr (fun i _ => H i)
    rw [K,filter_or,card_union_of_disjoint]
    · omega
    rw [disjoint_left]
    exact fun i u v => by have := (mem_filter.mp u).2; have := (mem_filter.mp v).2; omega
  change (∏ i, c (a i) (b i)) = _
  simp_rw [fun i => E (a i) (b i) (h i)]
  simp only [prod_mul_distrib,← prod_filter,prod_const,D]
  unfold c factors
  rw [second_left,second_right,second_other,second_low,second_far]
  rfl
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Rewrite the common-target price using only the two active histograms.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
proof_archive 1668 "hVTNbtNAEL73KeZWWw2mKRJIhRSJSKFIRSAVLq2CtY7H8ar2rrO7TkjPVVVO/EhceuYpeAgeIk/CzMZOk1BAkZLN7OzMfN98MylmUGA6RgNBBocwkMqig8XVd1hcf4OBESX60+LqNqT7UzQSLVv22ASzHA3uADg9qBUc9kCqKRqHKWRkLUUVX6LRu3yTzMHKsoLz1qVjJU5x2PiJNN2FGqbrrloV823/TuPcKevC/9q65N84ldYZmQx3XI7aYAklmjHGpbAXEEzgPVVPsEIILDg6v9C6oD9nDCpHdHSumABGHFJNAAHyk5uvIDtQRQf06YKExacf8ISo8C4tdZWQBtMBInAiTnDG8bRUDqoQenCPAwS+tCZyCNUSOcUd5UKN8Y7KmD49iOnGzO7oiH34DgeJE+ksOXkyTVasKKiV0QUVyQS08AUkdH4tzIWFSQskWNx8ZpwncorR6Ygep28qVFKNoz5HGLnIOqz4taQYCX0TLP8UPEezpXgIHqvlBEVGpHn8QeZFxGln4QpjrTJdpP/L10CmwG5eYVQZncbUbwh+/eRIGWkuXiXuHfm8IZOAH8XIAUtjpNXYMCnee8ZUHoEvyUfyZa34ckYom3FH13VxTGfrhEqpPN+/t76bVKEwhO+Vmmo5wmggrIv6wqRRKXxBZ2GkM4rWyCmnMAYL4aRW0OXMFDsXZN2HZ0RWVTd3Avb5JvnzJqGbZTBbiqIgh81nsLdp6LZy3RD9suXCvZtp8gheGm1tVBB1LM1wy8AEzERx0cj28Qb40PM3EIVFSr7P2RpNrMT7l9nIqD/aWB6SLdz3wfWQt5A92CZmy+Ng2/CIJPsQgu7jQ15mHyYrLRrMpEKqCTFOdK1SGs5jyIF6Q02gisPICyPGCTxvx3Bx/QVYjzXpLO+sJm14N788tP9cEDGV04bjrUZ67NQlCsVBcjFF6FPPglb9I5KW/7c2ZKEf61teMdvAmm3LXsMmSd9X5weiSydRVbRfN4ZkhzvnjOZBWY1RsLZJ19bXxlwHlLDB3axMi8isz9qd+ZRKEHDO5tjKSxyGYWTnZbnzGw=="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Recover the three sibling flags before the histogram is summed.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt point arm applyPrice apply_point
  inverted inverted_point mask_bits endAt)
open Matched (seen seen_size ledger)
proof_archive 1575 "hVTNTtwwEL7zFHOM1dWWrRCVtl2QioR6oKcicUBby9lMNimOnbUTUjgjRE/9kXrh3KfoQ/Qh9kk64yT7A0UQibU942/mm/nGVYbWYQEFujkmEJ3BGE5VrFFA5KGi3TtrNW1KWh47VbABab28+wH5AMrhK/pGkMPy6294LWC8A/SnMZmjo1sqd5gcIwKDnTGOzU0FpYAJPDBCVCh/0SMKoIgTiK8Ib5YpM0fIzSW6irKU9E1AksU1cN4fywA9YBAZ55UnJ5yyT6p3qo5mbZzVmokumMPNL8pIQUzrD8pdeFj0BKLl3Tfm5yss2SUnx5j+c95MveFy5AYWsLz9CSeoUqpFoBalXCVg1EasKNQmtToJcF3adLu6KnFYOptIXxcQ/f3D7mltKPMefXIQwAUTwS9qVgG5ypk1c8fEgnfD5TiAEDcghdgrzpVTxqfcjc3mvqf1x7osraNKLbr2tNQzMjnUqsqtgRGjkX+m6HQX3hLLsu5sCnbZEj+2xGRpwXyhtCaH7WvwYvtgtC0fVZ02lryiVM0Q9vfAi/W6orVGdYk+WHjPhI+V9kh3dhkqoMBaMf8R4pMNfgnRaH+8vLkXnxar/nHHevEMQnrTtTBlyP5JzUuC7MVaqJJbxJczogBHVJqol8JMuSTsNmQlgk7vWXcP0wKfFyWcs1fQOaa5QUpDho7DoaTqZ7aBukBlHuG27Wn1Q+p5bmK3ZB3GQHIKoS6MPziaiqHGdR7hVBbWWFgFOZQ9b2OCaLhunzv8vtVBH81mw1lOm8P0IIaxxuA8RLleRWnLvbz9DgwjcTHYWE+DQztPRa17hOgkv6SBpJEgVcrY1ibx4bGhT9Aj94y9a3HKQpTKJCGi56HMbAnZoHtjuwskt6teQN1j6hF5GJr+NX1DeArO+Vj6/BqnYqPPESdOzeYfm3YU6CCteLgjDhmdjCd7gmrXVlRQ1cUwiINq0JaJEw4NkEEk7UBBRk0Cmuumfz//AQ=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. No common residual class is needed when the two direct populations exhaust the group.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape)
open Live.ScoredOpening.Collect (Seen mask Frame Series Leaf unitAt point arm applyPrice apply_point
  inverted inverted_point mask_bits endAt)
open Matched (seen seen_size ledger)
proof_archive 1566 "nVRLTtxAEN1ziidlY0fOaD5ZQQYJCaJIRLkAAsuf9riR3e3Y7RkmgV2EZhcWyZplyAmyz1F8klS7/ZsBhBRZM+qqevV7XV0hixB5gZJ5AesKa8QIsY/q208b+/M9oFAsw5S+CzK9NuKMvgvCNeIYExKvWnFCigus91TMZM5SZLkMy0DBiilwzhJPcSkI5cG3YR2RMpNZ2ag9MsyHCh9jqoQKAaxq8x3cMVksD5zcffq3Ma/tXR9b8cjd2olXo7GDm9o7iplmAP6a0AlTCLSkU5Mce0uGE1gcl1T+ey7wVnvT2Uv4QrCQuiBbWzjIWUPn5BHRaU50EjuC1JpZlhQME5v4a82z1qyZ7sxNLHSwcQvTN7Ad5XJo1jfyfJQJqs2v2mHSO/TxWg6arj9Qk5ZJ3rnZdHww2j7Y+EmtwQ5qqMlordOBz6zTtheBUkQyCTuOPYXsADJlC68OmAdewQqqcMVVjOr+IY8Sh37V/e/r/5Tw7uAQBU+7Sz+m9l995bimAek78835Znt09Sy/2Znlx3RSs2aEPtt6ftqotz+aqGNDyRPphnfThCNFDN5oHtOlYl40xp62BvaRL9moL7Yv8ZTKoo6rzQZWKfjSlFvQk7BM2XbPhmbgReyLfd2Y1VO/aZ4olruBFIscVlQKgriYHxJx3LzjfIWzU6fBydwJvDx0KbcUrozckBeXkgt1XmP//hmOCzm2ZjdhUYNhV7RGYDKVWOpcNHotu1bKUtckG6UZSns0PXjOuKyNbcIg9sSCdUss2NlgcPWypUlzdV0mPaU+GcL0CuX2eQOEFMkaZ3q9ummZ6FZVzn2nur2rd25TiVOficBCOcfaV8c/cj55alSUvluwJHIyuXK/sFw6Oo4UrIZFyd4/"
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Separate the three sets of active labels before the final two population averages.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
proof_archive 2259 "pVXdbtMwFL7vU5zLZIsqkLiatE0DwdUEFx1jP+oiN3EaT7Gd2c5KC9xNE+IKIXHDI/AC3PMofRKO7TRptaadRis1zWef4+9858cpzeCmYtRAkEMKezC/+xnC3j4cs1vaHyRS0fRdSQUT4/4rWRQ0Mf1CTuAKctjZtCkjCjelPZNTXOZQKnmNOE0h+AhTmMHScZ8UaDD49oYJjVSOKcm+9AA/Qa4QVjD/dg9S0BABjYB2gJlIC1hD44BMVgrJO0tFtVEsMScSArT/+tsa4a9Bk4wkRioNDZEQ9p0R1FpYbjugOSmKgaHlpjjfg+onRKWg/cP4xxU636l9wpKn067t05UDg6wSEMP+ATwPuyxmNk2jKR5SIOWBfVsJFBdyckshY4IUEDCvL7wIraKtOgMIqEiPDDBUAeq/1lklkpyIMWZsgFRUViwckgcOJIqyXahNJYUZ92e3qfgf+fe8k6boYm39YDFh+WDBxNDo2xnlqDvK00eHsj3zW5iePoJp0s10pY6erP/2any83pyUMXYyxGjg41nljpvcmma8xJYvpnBZt2vkejPaPJiizSMpsseXuM3RtS+8KhxI0tQ9ZfaWmMj1TESiUZQMeynOyAkTKY497KJrKFDvl1IWdpLYplKEU5jf/8Bh9itcM96cOFRUnCpiKA4GK8aZFaMFpw48XwVnDrxA0NHVOcGoPlA2zm2LWiLB2e757kWIswM1ggyCDeGfUMV1XxuCwj7D7xkeF2g2owsvYVhnPliegt4MBWE6b3Y2Y93rEtObJ0rjA2MUy9jbZ+vH8yIBi01Lnuoh6FrhCB17wiOiqQuzDca6aSNzdr7MLluTiEshOSPFEF1WIpNFWh/ds3cKykDh9U3fKCI0HMYQXEsmTIypKaluQ+jmENbUPx80Tqzsf/+AmsDlUTS//w6JFLiWGJQ1ctoM6yvNHa8rHuOOsbIzwFWIsp2GlfNwRdsGXLtibF/iymHsfePh7RUdN9+AU24bhiq8mPvc9nS4BtTrQBMO68g8cVvYNYu47oF4UfAr+HkHfuHxJcpeZ5uDWiKciv8A"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Recover a rank numerator by summing the certified score bins.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.ScoredOpening (price)
proof_archive 1192 "jVRNb9NAEL3nV7zjWqxMG6iQIgISqKhICJBKTyisNvY4XuFdB3+RgnpDCG5w4MKllx7gb+WXMLt2UgpR4ZDszmhm3sx7s04pg3FJaQniBBOsP3yLIGq+PSjLgq8VXx8Zh/0DNmxv1NQMgR07jnO9pAiT6QhYf/qK+ZAxvi0hWrfUyWtKITJdN88rkxBOUKOCRRdhHsVN+VQ3oyansiKLOuEjVbooIFahn++RP/6o24exa4Up/yZTzE8ZvuDGkm2Yd6/Pf1hv3IJ4YjqKi3Jx7HOxiuT8FDz3Qq/Pf3JurjvCIcQljAe+AmQyrs5Q4G4de6ioCXtbdKA2donSFad42SdKrhTTqlEmy2QyG10JOZR1a5VpSNEbacmq1plOmkw1VUuzLSW9PByzW6H3lwqdQeTequJOF7iLcRS6ulY2kXujNu8IHdafL3CHxw5pga9AVvpsSc64Rbzc6mdS5EFD5kMMC7TVdaPbTRzsj1+JfdwYAKItVwPbk/9GCS39vWDXpouNetGmzE6pQoLStbKknWzD//rjF3h1UtPNQnz1ljVlB09qA/1Tv9ymu6RWDFsTRbPdy+C3WpqUlfQBvuCh7KmT/ATihB+IYgjZ14t/g68oM47Q47tFhSorkLWOqVCY3sN9NRT0j0xVpFP2Kz90OEKNwPiR7zsjqpVzgaKBF16COce0LiuLFC+osnXsw6AbHG2Sc55V7AVxL6KwK/963T3foJVOGmXLVPkZQ0HfrOf4sRsGd7p5yKf0jvBJUGWmXOkcLZDPRr8A"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use the certified integer population recurrence for any passive distribution.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
proof_archive 1777 "rVRNb9NAEL3nV8wNu1hRqTgFAopQOaIgoKpUpSt3vY43OGvLdhJKqVQhVJUbReLCmV/mX8Kb9WdC4MRGsXdmd2bnvXnrQIVU+DqeFOSkNKJpkrp4vVGZVjmNxpQm2mDt0ONf6g4CDkjynJzNvu3l3T0tPF5cjCqvSwekTIADFoMiUkmmlpTpeVSIvFBp71RngdlLbegxUg4Ioy4s7TLQuK3WD4IXsY9CUlq4fPTFJYIif63oGIn6y4haGV3YBA/hwOYsjLE729BZlc+rX/Ycr7z9VgEXSOMdz7A118uUzmAKmSyXM8uDTNYqAxOTjoLy9vtDKr/8BJxp64VxAuNdOnzrX8QKpoRpd43GyF3e3VBNg0cTcnq4py6VX3+RxBQ5QNahy89H9nnk1mlaYv1g7Rup6GpPSdd01ZUEo18SzLqk666xtgdXgfX/gD/i6SE9pQCnR9Iatjg2YdV0TGhKJ9ZpqtCmne26YwW0oXMyFUQHdQSZv2FngGBjKQLkYMTwzk3XYG2ClSx0YhC70UUE1yf6qLKExs+qJiUmvqSzNNkIdnuJUWK5ij38BeazJ6Q++LKgKjJfSYlMOkK4LRJNR67Uzmsx9YXpnPa6Ouor1NmveZ6e0tjm47Gzy9kvZ8R0kHmwUlmV3c0BkEyb+aBZZcCM5oFHDBWpEtkw7VpFt27P3mAPkHJVDNmdr5aNiWnFl5+ye2YP6BF77OXSj1W3BkvWVQqrh/43wIr8YKebmJe39380fZsEKL0ljXaWWP5bjiPXre9SNRhEVSOFK4MNguXBSGOrBpGEwiTGqDkcIeiHAASSXlzi3ue60GtdXLotqjHtq7/GCZhw/F8wW73fov+VXwylnxe2Za3RCLxtCo9K50yFTMw842+eZUNUbABrK6CmdWLnYBZWg8yqzmtktqOonuSYKuF2ZWQq1Eb9g/zn4i/EV+dzRPXN3QbmBHrNGXUYlp9vdlO4Q1DGEpNKx69F8h7YosAd/AY="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. The first leaf tracks 4, 8 and 12 in class two. The second tracks only 8.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
section
variable {A : Type} [CommRing A]
proof_archive 851 "nZFLboMwEIb3nGKWpq0im0deEouyYNUeAFVVRYsJSKmJKH1wgarb9og5SQePHYXE3RQkRvPN79/DTCkrqLpW9cBSWEPWKIhh//kD1z6wHMmNLKoDyIwksmSdeAAp5hejmmPIgPtwiSwkJjQLiQUjQxhglo/Q1rSLoBORpqMEk1gr5/q7ONFz47bUVRH4xwdXBDkFQSGkEFGIrZ/X17Lt5DO0O6lk+c9RYE8AbP/1DYMRX2GTrJS7voZh9lZsffrBQV/LbmWhZjh4rl8S+D4kZh8ptoiXJPA4oHP3DncvzUcvpbrH9Kku1EY6J89co2dm9rkOFuqOD5VwIp8uYwrjcw9Tmbs8FhPICS6PjI2HqaxccsGdVJx3YkvBpHNLQ6dN9LeN/deTB9f0gMpXVbXbkjY2bqlRG+8X"
end
proof_archive 763 "tVJLbsIwFNxzilkmVRSB1BUtlVClrqhaqSobFKFAnsHCsSPHpU0PUKm7HqIn4yR9zgcEC1g1C2v8Mn4zb2y3JmMpR5FK7ShDQBAY4kFqXIcIKsYTSkWIYQ/81TR4ToURNH24sc0RpLwQqrBBwqOrmg8EgRT8b/f9iwHcmjQmckvxy5Jls6eCtNSr+N4oRUsXK5bizqRKwoB7gHQ2dggeKdUxC/e5Ux9VvE1VyJZGWFQs86aFUVnrrfPUnLygxYfLQkmH25s7lDIvYLSqMNt9/WChUr2JPCoMN56nWRY9W5PF+cbjeb6JPsmauu73fpP0XJtnmeZ0FB8OMwy6GTjCQ7W/r57M1VKOvFqh9lJC2tLNFQnHKqWjopYYQVijzybwevEqmhA7P/a9ScYwlbLEG/KRzbxm1D6giB9AdE4zOfFt5Wq9N+6T6YxP/8vdNPKXk/T+AA=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Track the two inactive populations separately from the active labels.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
proof_archive 1742 "xVXNahsxEL7nKeaoTRbjn9CDaQqhpATilkJSfAjOIkuzWRHvaitp7bihtxLorRR66amHHvsUfRQ/SUda27Udm5b0UBazo9F8347mm5ElpvC2UuiAZSChC7MPXyLoHoHT1gJzhqepEtCEdgRXkMH+g42O35B7LkNtMIdUGeuSkZ4Ql3VYQpuerXT0keF0DyDjY4Qzv9REYoC1uudoFNqI4lhaFaAggaNngIU8dqAiwliVl6CL0RQudYFJXo3id2h0MOiX+EXMpawN76GwAXAHZ+ton2JcclU4lDE3eWwzSp21uy9UAYcRzD5+oyyGU5AolMSY0IT3MT9/rEZ9h9ZKlEqTlI8sxgXeujqHRZpnA6IwE7j0FYkJ37BVnlSFGieprozfFRkvrtGfGRhrdr0iy4rsk/uA3K3t7s6O6PYD/7wMG7ql3Cx069BztE3tnbo1l/ytf9IteEi8R+jW+SvdOv9Ptx3uw0frFoY3uUFSbHWC2TlZlKWlye4hT0m2UAKD1hkl3IWGc2D15BMsopyXi3WFT4D5WX6tS+LYwIfumESLPpkskXPsKTBV5+GrvYle9AXB56bHV0VdR0khCZh0VEv3W/ogQM7LhAQI79A89C64e86ti08H670SDrYWWepJfDJY1tAgtf3dMSVYFxpm958PqI5f38Ndn7wXfDhCskWoLnlZ5s1m6B8RhQTZkFsk50vuRIayIfQYjYVj6q8+xaxfrwHxIHJVDtZTY2ycquus8aZsDLm4oc/153uCGqH15IplBzLaNo8LZi7HvBC4ce+yZb+HMzwlqgjoQOEA2YKo9weizg4i7yy1VU6NlZtGlJCcD858msNUC53npC7b/i8ThRhurRYg4tn9J2KchBvhFXcNQRonOiUzXAw9osdbLrz1Cw=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Split the four-label block at 4 before restricting its occupancy.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
proof_archive 3404 "lVZLj9s2EL7vr5ijlGgNv3fj1im6fSCHFEXg3haCoFiUxUQWHYredRAEyKFYeHtKivacHgo0yc/yL+kMqQftlZwEWKyp4czHmW8eZMRiyFf8OQNHwQR+5lnOFDxmYezCZAo8Bmc4MZ+77RYUqIRl4HQnu9//doGlOYPeSYQgAjfkoBllAKe40WEyRPWh25mHMtJGq1AqHqYzxVbgXBhLGMHu5k+YMclZ7oIjIccNfVwT+AnABQzhHjgJV7+E8jl08YNl0fcKui7c1/sD2nec3qksoCYl/D24azYozfrGrH+af5VZz5gZWlWTjVsZ9eE+6hbkfUa3OqCrD+gfQRy3IZzgSUKyJaykeMbmCl4Rvwe8vkYyiSkJuz9uQGQMqU+Ig1wL1LUgARkpLYjFWrroGbQmMSECt2+AeyBZriSfq98E5Xa3/USo+F+5ZM1dmIL+mWjAY9qxFJlC5TJQHSPZ22V1AVLXG+TmR1FBPn2J4ClGO6OvPVzcSMIrhk2RcooQo8eNj6hpFP+j8CtJriUUfyWqDyiQIkT5kefPBEdvCY4AtA5EbM4jVquyQ1WN3Ky7sHUJslk358sVQqUv4TIqtIOUxcqHUKFriFPwHHOK9P2H7wJP/+3ef4Rvv3kIbKNgo1cW1MxbsmWwzrjI9ApRmfS11kLyLCpZFGuVoyfgcPTWtCz2Ka45MtVFzj7AOexu/wXeuQpTl2quTvis7mldFnXL1QzLa7gsSplFGFgYezwOMrbwa6by9VMEnpXFbPKsk/ipIk2HEqAm9oCJC5wGGbZFgvWcqBr9p7K0iwi95th0P3CU3rb6sJ84tgmxPeM1Hor9NH2IB3FcgkPhoMgtOU4KeqnthncpNJ2vCSyWJt55EmYLFqFKADJOKzTRmoQeYegpalrpyEysE0RFE8LlY37FOrM5jp7o1xXLeLbo/CDSFNPWQTp8WOcogjqTCynWK9OEnV7l23WrbzT1yvXA+Ilj+yv8NP33ApUbIRFxt32nE7ilxHnVFi9Sp7vjErf8qjDZC99KZXNwfSu8TWt4Qx3SkRvlMJInCLV3c2P53/x1eJnXRgBzkV0FEsc8lho5v7t5W7nY9wslEyQVrH84XQ668ImnvS3U9DAtZ0gVb9wa78jifmytzzQPx67LoylthYVpESBYaXZejbyxd/Z6Yj852hIfRlEQ5rmYW4PnESWhCaS+LMpH0V4qWumnWcztVBjqKR96DGuweiAXq5xJpZfUY3jriazE016ij6OyKm7/KV2xR1GtOP5SxbPPKZbXxJd0yqOyYtJQLlhr0ZxbGe31qVL6LZVBRy7DVYBJ88or6hycyke3kvb6e2Js72C5Tv3SIXKk1Z8Htj9d+6Nnfwzsj6H9MXILsqYwPjJeiyo4DOhBc0DdZnFvT1ycW+0Omo2GzeKRLS7GIZYeLsyls89XgOEFuLfOYpFGYF511hOuNrv7gpzZb0Z60SQnTZzoxw7eHjhxTAkRRKOmR7+YYS/xElZFtM9ZIrzk2ks2XhJ7Gs4jOP/kfw=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Resolve the five depth counts of one first-leaf arm.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
proof_archive 2446 "rVVdb9owFH3nV9y9OSVFfGzThNSHtuqeug2pWwWqaOQRAxGJk9kmW/s89XmatD/YX7LrmziENnSlmhAh9v069/geE4o5LHgGzMAQ3kdSCwPngs89GB4B01m0EmCGF0JFQntwAEKGxwb60AaWmqVQgwbroBVi1jiS4h0mLaw2XX8r/u0D/1karxOpgZ0USOAN3N/9BpecKcAkcP/zj9cE9lEEFmwBvLo6gS4WYsvIfOBqRQtC5vlwAr2HJkuF8XyMBDRbwIyx/qEe2rq1RusxZRNV1KCI6h2qZ0VhxOuHMApj15sSM1k0W+ltAnJL7JJnojgnrOVd50VlRGvf+xSKiXQDXdvxiLssCNeQE5oSHa7Rtd/G1J5jh3x6jkZadakWV8lpqs3LDvARIlZ0bYPyGoUsSWWaRDxG2vItSq9BR7eCNqlrA7nXwhFNlUggS78L9UJk0tmGdMAZVwbrXxiRIQYbaimRcIRl14lQ3AhcMcdG6ULn9PUGM8SYeWZXbuBLDzQteS7gDMs11cAAPJo2Pgf07NOzR89ulR1gtuRyISDAgCcmC9rkvP+81gL3k0ctcIfssJWdaqXYtZyncbjFjo0kD3JQkVzgi/oOV2f+PMpFgAc/xR2eZfENMi4X6lgtgNWOyqaer6X4gQPTquhjT3Bn5YVGqsj25a/UqQvej0MS9iZ4B4/Wi0w72bQeXRyQADPpKMkglUjPVTmzPknPtyryraYC8c13svOTdWxJ9fEb8DD0P3LTmXFtAjRsFiXtdB5OgzafDWnS2BgmNf1Tf6WI2bg98UhctBxv5D2phr7WAoEeRR2sE9ChO6CP4GRrvQQ2qv6h/nkPNGAcIRon9DFxXGh1XNu/LPcmcFQKoHa1Fd1tIBxULmkksflznOHOxQwBh58yIRF/5zSNYzEznc9CJbqjDcfeu/ix8BhdgZTUo9tytKHL7TrSNpfNfyjlWrMyOlYJethhc6su+jdc1WXz1c1lZRsj1wHd1lPaqx1tmc1/HlD//u5X0RqN6UilYSdZ2fcgWfm3QqW0b9d2UVRT87i6Pty4+lm81oEFPG1WS4JN6S/Fz2WpnaYJfIZU/gI="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Price the two first-leaf arms with a common exclusion set.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
proof_archive 1595 "tVTBatwwEL3nK+ZoJ8vS88IWlpI9pbSwIWQJqVG9Y1uNLTkjebNu6a2E0mOhl3xCPytf0pEse52QlhTaNSvZT5rRmzczsgVqwgpq0h8wtbiBaActFLCBGdx/+RHDJwIDlr+WUhm0cIIi+3wA/IsKYpjg/tstaIUxA4YB4wF7ox3gDK0HMt1QDDNvSWgsydSeaojY/utPZ8SjZZNMpFaTgUAjhrk3AbhuJB/vmB1CLchKUa4s1nD+WtAV0DQVtAHTTRbesYPDYAkP9p89sbeF2Rzet7y/5DNW7usBL14oxBbh2AW8J79iuqSVDRwKaf2MarPgUObPoDnrogvyAyvKGrJqCWSN4nH+EhqVFkLlnJoVA5SVPZnlb8ic/ZnI2b8iQTdwEbI1ySQZm5T6JrxlgnoMMxteSeaFvWTLztcj8uP8Ju7viCfhnErUSdWUk372m5MrxNpDNR/cz8eT5eWBHepappigaiqIFqzXCkkiJ/X2+xGX9x3Xm+oLPcrdeiFqdMthZ1+xC4icEyRhERTkjtsYiJxSW6fUwjnaxvFQUUZWNfdH2cLFYOHJmqaamFSU6N4uDzaYgc4yJHbm2o1E1THpeJ7DuucXdxlj6SGD6ERucbpKOdzNmxqVVPn0lS5LzuT0FKkyU2MFM3jBj/MRGfkR2d3ROo7jQafrRv//5n8qrk5eUddl+9blykX0N9fD/n7Yp2PXpePcpWOPtr6a1wwO10JUy/TKPOoHL40XgOkdhpRknXbjGuXmctoEJYd0u2rd36ZJePqemnCFIoVx4OabBHYjwLfKZF+9rmu8SJBqldOC8nFB7mJe5uhwx1dR4PDQ+bNdtSNX6z6cxhTjSgV/AfwC"
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Reorder finite sums of signed prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
proof_archive 1750 "rVVLbtswEN37FLOUEkEHCOC26W9loAXShQ1DEGRpJDGVSJmk5Bhtd0XhbQt0k1vkIjmET9IhrY/lOkBbVFpYnJk3Q755Q+schcQSyroIkdclOByuYP/1pwtORl83eVQh7L/9INs92Rrrpa+rCdDTwAUYGMpII3DIYDpaO2nNYQ7TZzYygzkBp7DaElixsgLBiy0se4RntqHqMiC/xJRxBFqFseCZBJkWYNKF9FLCpxx2X3+Nguehqcl4NtEtJSbUUvLp8YFO/WFb4RdYvsaYJdGqwDdreHwIwFHke8u4Qk1r95Q/ghryTmg8kOfsd9+BwX63A+WNacuAue45Lhuz1xGOQqEZaGU8qWPNBAcFtaLztJvze0dIvg3TOQV/BiwrvbXEmHYMnQis94WBSg0RJcsjYHnP79A8Q1Mblkcey4PTgHF3oyTxDIR+w4QpLdkqmCSYEiLjmIDD4BYKYu6lEAWReG1EiJKhMvRdtjJ831tbTVqCDQtU3dAjLT0z1qB/E1M7k3cVcmLDfyWKAmPtC45+JTYoiRvPQpSF6I04sWtrT0UtB0d7xowT+dKPI5mQvO36FtRoXYBu1xZDXXcqFn9UHayN7ufqAq7N8cxYJYpqN647KJKl+jeCUqM/GZXHU3oHW8gh6ZR41W4XG4QDOiVcFGshFbSxpLZ2g4Pm7o7md7Bu7dgsOil0TFDvDrkdkaYoqcQcFrSXdc1oNGwFZ365cAepFmSfgSPBnLMfohlGqQmlCuO2EnXnmLNJB/aOih/VHvg87IHSxVER26w0/v9RMj0nT0nnH2XzZ51xZnCgc37Es3mevE0l5PL8xUgjr857iFLd35k2+waW61po0kDYvk6JZdgd2qfLIJfuGaM6Z9Ru0HcmHB3j6Frp/rG87p72Zt5Bh8HkFw=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Count the two sources of arrivals in class two.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
proof_archive 1556 "hVRLb9pAEL7zK+bojZ2IRxVVVLTKIT2hCtHeULAWvAbL9q7rXZum5yri2FTqhZ/HL+nM+oGpQnKBnZ2d75vHNw5ECGEkeTJTGTgljOHrlmeCgRNDgdbx118G40kPYK1UHuBLI+jdOwZ9fOMWjKwhuFDCCH/RGFzHrDr1rwvGegFS7KJAnMN3wO1TdrPeKqUFsl7BcEm/t8saw0JoC2Ew7HMktTAwFTxEIAlxF0pnUSzAsGWMCI4yW5GPyHQkptVDU+UirUr2xffLJWPFAEIGd6bOpjqPmpwIvXHH527bgCsLAM2j/hJ7dv5s6GLLGGMwAcOjBK+ddhIlFlXYglaPCLTlpYB7zO3Sw0nNtuI60t9Enr4wI6Jz6/TcZjotBWCD0wyUTB5hUdF4DYt3mr3XMnhYip+pnXd8+g2ZiqTxeRB4s1wFN2lMZz+NvZ8iV3R+QIp8B4v7EwBddTgRygLQP0XZiEhu2pnpLImMbzBSg3NHYxN5JDQcn/64OLQDVjlrb9lLUunMuprvHYXYoWgwUJ76eNw/Y2OP+z3kXG6sdAfugHnWUZw7+uSo43DeVqfGRrBamgerFnvTqNyq025FWYvucNJMndqlYV/BrDO4BOubk/WG0BoZTZEtiaR4j7pznOGY5D5umtbE0UI7zu3LzlHFXQ1vYbEeuiLtthRJNjzD0xLPAyq64iazT+a8Ww4UMlRJUEXPP1Tzb4SDOJ74kXGU3SqSVh4CWyNAF6m/VnKTQx4mEBb0RfBh8hE++XWw3qodvLqtF/OqFGGdy9r1BlATieVQ/pU0pp3UvbRIfEz61RKK/0qgLWu+WhRYd8qqzepofr5OX7i5WXNtfCTzWoP2tTVUiEebDNdarduF+wc="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Keep the distinguished leaf and the other three in the same occupancy test.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
theorem picked_eq {r n : ℕ} (T : Finset Leaf) (h : T.card = r)
    (hr : r = 1 ∨ r = 2) (hn : n ≤ 6) (i : Bool) :
    (∑ R ∈ T.powerset, sign i R.card * (((r-R.card:ℕ)^n:ℕ):ℚ)) =
      (hits r n i : ℚ) := by
  rw [sum_powerset_apply_card (x := T)
    (fun s => sign i s * (((r-s:ℕ)^n:ℕ):ℚ)),h,
    ← (hits_eq r n (by tauto) (by omega) i).1]
  simp only [openings,Nat.cast_pow,nsmul_eq_mul,mul_assoc]
def fourHits (n k : ℕ) (b : Bool) :=
  let full := if k = 0 then 0 else [0,0,0,6,36,150,540].getD (n-k) 0
  if b then full else 3^(n-k) - full
set_option maxHeartbeats 3200000 in
theorem four_checked : ∀ n k : Fin 7, ∀ b : Bool, k.val ≤ n.val →
    (∑ T ∈ four.powerset, sign b T.card * (side T n.val k.val : ℚ)) =
     (fourHits n.val k.val b : ℚ) := by
  decide +kernel
theorem four_eq {n k : ℕ} (h : n ≤ 6) (hk : k ≤ n) (b : Bool) :
    (∑ T ∈ four.powerset, sign b T.card * (side T n k : ℚ)) =
     (fourHits n k b : ℚ) :=
  four_checked ⟨n,by omega⟩ ⟨k,by omega⟩ b hk
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Evaluate the three occupancy filters before applying the table bound.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
proof_archive 1402 "xVPBjtMwEL3vV8yxyUYRXSQOlQoqXJAWsZX2iKrI60wabxw72E5KOaPVcgMkLpz5sn4JYyfZtruLEFxQpNae8cy8efMmxwK4bpWDiYBrkDCDl1rLCCYdHS9L1iCdK2jptvv0PYLZ/ASgFM7C1L95GoGAuDececNZRGliKHRrXnsjmaYRVJQ57s8pL7W2SKYYNiJH6KA9cSVqgzVYbJhhDh+gWXg0aARa2N18OyUsP8i6vLNGhAqOQSOdrfjoC+w+/4RnhD08smKtMIe+wAKW5J8HB8Xfa2zW14kHx77B0THE7W6/gqPf29B32ugNGosuCbWoiks5MznlWXjMMaDKLQV0nk642lIWs4F3HmyG71fAHOBg2918gUbwCnPywBvRYXrJiar8okEl1Dp9paVE7lKtiLSrLeTIidRoAEYtXZhUKAmm8DTSA13jmlFzyXFqt9GH8UOceRB3vaLUrSq0zEcmfRI79tDWWd3KjP6p+/7iI6yoG9BKbu+eJG+Zp8W6R54MGbwVPzDuQiau1TrggaJVkNE3f/4PDmrFEHF7yYUmPAX/R3NeO1XQjmFqjWFJTqdREhztseOJd+xH2y9un7SDcUmDYElojgm5oL0uhGJyqZv+iXcu7+luXLrs4MPVb1R5OMlGCpc5NLVNDkY26oDrur8jQcBHJlJBWfmRvMj+Jqrt5xiCStYhnFPbVeCbqPOdeWVJzHSRSUegOIdJjXUWaEwJfVlFx40EIo8EGbbDL3MQxih/KuRLDKM9Bzm2nRxI/Q+KHfX3Cw=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Average the inactive populations, then the active eight-label block.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
proof_archive 2020 "tVTNahsxEL7nKeYoxcvin9AaU1NCoZeatpA0l2AvsqTNiu6unF153RAKPYRAb6WQS4+l79B7H8VP0pFkbzeOnVCaXnZHo/n95huZROpCZmB0WUapXsDAiUBMweJYcehAl8IQRqqS4RFHW/FmJnOVn4UvdJpKbkLnNYTpxR5AsYBT6x+8VHlYzrNonqsqivW8GOMtT1h+JoGQ9mB5dUMHR7JQsqSwDxG0UN35O/XBXf0QIsxTqmwGp/eXPN4zzdZjVmxpvfdA687rUVrfoe4+eutYcmAWOsrm6QYECyXkHQy6HoNpoZn4v63umPLT+zt1hf1ppJA4kctDbMM7wPL6awuWV98+wuUJat/NwmM2TSUeOR7dBUms2Ibl5x/AKUYGIFNWWiy4rmRRwiFS4QTv0BSEc7uhMHCWtQU5nytpAA3QDNNMGX/v3LyGY+WdJxOStASlNZAJqyS8skcmKpZzubF3ZHoBQnI/mDY8wxAUsFxXXrIOMNoRoLcjgFXOdKmMqpS5oFiAaAzVvgLBeicCpEmkc+n+XGcZwk8eeAsmkNDAgWOdWFlqDjxYXn/BpIuICRG8ZibkrDSRjlEcAzMwQgf5gXErCRlDrFMhBZDm0Fb4M8jqGQzRDa9FwRabpO1vGUOGzm1ouwwyF1g5EAa6Dgdv9cyBCctP3wFZbQ4NOrTQpKHo1XTDGLbIWyFQ55wmGGV/derhSSNvDVMpHskqN/rRW0uF+ghBCtZ/D5rKjYVtXJPehwl8lCb5S/Nv5N9FfL8UDfKTymZJ2EyuF6G5Adj3sSyyMoxVrsoEKmrjOzPcmMYmoNifYKy2lchq5m5WNsOBy9OmvtaNrdlO+u5W0vfvcp64l6JeJbejNpfvdM2NdQ0dpECFwe23R2lzW+yr6ebkuLCL2oVEKCSkMsJKc6QqSjqO5Dk8jzDDKHTq1Rntf/1Eslk8bgG5enHyswI6Ti6wSm/tieHrDjxPA4/neO83"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Represent a finite nonnegative sum by its two marked coordinates.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.High
open Ranked (Point Poly)
abbrev Probe := Point → ℕ
abbrev Calculation := Probe → ℕ
def Represents (g : Calculation) :=
  ∃ P : Poly, Ranked.Fits 6 P ∧ ∀ f, g f = Ranked.coeff P f
variable {g j : Calculation}
proof_archive 1336 "lZO/jtMwHMf3e4rfmFArumNgOHGcBBITQ3qIqaoiJ3VqF8e2YvtKC0gMCMGKxHwLAzwBO4/SJ+FnJ5c23KmCDo39+//92Hac6ZY1QJ1uIDFwDrkWyqWQeFyb7Ax2X77DI9xfx/3D2/35CeDvipmWWaachaT2Cmq4eIJ/Bv0XUG4wpmW1UAx2Nz9miSFn6ZxcFmQILTdgRWNgdkXVa7bIKs3qer67+YmZOEargQKnuNGlo0JBW0scg8IFxGKhywthXdawprBCLSVzWmVYMCaxN7RyobUn16Gm68WuUOJLj3opFjuQsESZ5di0Oqp0iZ8JrKDe6+0HxaY54TlhOTYOTjryTQmfEjbtfeWIUw6TCUzvxaSV3IxZFdQYphbYB8uNwK2BrwcGyUCpi4+I1mnGpEAMPIc1SudT/AyQbEUle0ZlBUmFTHYfv6X3ATtCp4IHgdC/sdnr7+W5liorqWMLLJScktMU8hGUy6KT+/vXWPFhny3hW4KXpm80UGio6RDE+MCWDlx1XVvm5uDDhQJkswW+7frcvauF5aJ2Af84e8AotTYdRXVL8a3vVrD79BWCz6NModX7OEzCg/fzBxAEBDwGFcMOAXsQ6VHwr0xmpLeYGm0i2DAJj2J/FkItfBW6YtRaOI6md7BliBGDh4czm5O/n+hz4ew8nkIRQju4Mdv6qsJqgqM9DteVGV4bOvp5ZMjkuEiwum7YkqZpuIBh4r1lYFhqLSPDSO4p7u6gG2H7L1geaiotiy/Zg2s9664sZgyT8y4mjhgi0pM/"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Read all 49 coefficients after the high digit certifies the mass bound.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.High
open Ranked (Point Poly)
proof_archive 2357 "xVZNb9QwEL3vr5gLUgzRUlChH1CkAkIVqlCExAltI2/iJBZOnG4cdpfSW4UEJy5ceqmEOMDf2l/CjJ2PzapF4gKnxPbMG8+beZPEIoG5jE0G+7C6+Ab7B3D/5N7W9ijGg0TxNBUxeCWeBloWhpGBtT/Z3oM7zav3mhfvRDyWRSwWUDLrHAsjIgPe3CEz8BJCmempsChvynGp6goQJ6kLkHDwZAS0a8QshxYylqk0zQ0R6lYXnIG0kJ68tePLuzuMjUwm9Ezk7bVDcQpeYG+ulhgS0QEa2EiLJIGgy/CgPSh5hI8mYNBliJe83ZoYbbjCM8xhukRQzLqOjNQF7s2lyXDrIxRSYUJQybyEt+uO/voN/EHUifWMdFEBRyyZOUrAoehCLa+Hct5D4GNZmXHOy5Dg3Kqqc7uaADcEvvry3aLP5vBWZn5DxcTtySLt+HT4oZI5luKsZfQcPGqaJuoLaSp4CMEGzxt0rj7/aAnd/Z+EZvy9gCMKmOGJN11aXObILkUkuZIfBDlQay4gW1DsDELwHLHCURnqJMR33M8WrEd+2fPiJMHH92zumLVNEuoi0SoeGD0CnYuU/6OC57UKeRz79Ix0joJr68LwtvddF4gFRwW/4maMpqES5AEerckN1+6RGAitPbjDUs/pkB4zmWbGEhwjq7FAYrbgsesBBi8Zqjjr+syGC0uaEOvCHcyNYXMtsaoelaik+qBhub+6uETUg26AdEq3J3/fYxhkQPRfiHTT9U818om4iFfGVqVbIMHXy3XSsebmLA27sxSJesZVVCtOqaFCZ4JG92tRzkQlCpRoyuCsmcjnFs5Dx31I1ybhHCmPOPnN21KdPNjaqEM73ueQoAu6d8zqqeGygNXVz8DPAl8Eq6tfdIhXGbnbi8DvR7RNT5yOGuk8Xe+QRiyudVqLw15c7eAYmG8I3Haka13Xqt6NE511TTMcW4yNzYyj2pUhuvoFssS6mlC7V3UUNV7bezazow0hKWNnBunG9PI5apN7blnvv3I3fpj6VCn26tNX5NBvlUq4uY7DSqjEBrAntCNOKbwykxuvvbsufXdbZM864X/A+pcgI8K6YeCyQbtSVy6pQ6t7XEoj30uzZKyvv+sev/kHoDYYDRT0vBVOXVBMOPSbH4PG1JJ1TCw0dtjfBuWAl9oYCLbXL/vY/Yyx9TkeXafcqS7qqjt3PkQfaRK3fgM="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Bound each pair of active histograms with a common denominator.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
proof_archive 2296 "rVZNj9MwEL3vr5ijnUZli/jSSgjxsZwQoC6IdtFu5CaTjWkaZxNvt+GMkLjBgQtnfll/CWM7cdNS0CKhXOyxPfNm5vk5CaZQxyLH54jAVtBABgkcwfrTdw5HD4GN7h2tP/3g5ywbJBxuAbs7un3Obg9Wg4ZDAOy5XGEy1NfKbuMHCTm8RnmRaWBvO0esBg0SPkBOlidK5WSawBTGND3JRIkm1gHAG6wW9XBxlWtZ5jKWumlPjSmULGK1QHgLNYyAzaSu3SKHSX9V765OISDXAA/O2RgOHcI4E9UFJXwJ2xg9ulOLDFHT+AbARUzplkJWmJhCXlqUGk63kNDZF3KJw5NY0b5XJRayuBg+VXmOsR663GstFiUc0mfCsFp+RBi3ZY0VpukNqroNrRLF3GAyiH6r2mZR7xbtFvjWHugMCfICCF2lCfT/KZztSqyWWBGytiObyrnD9gw3LdVilpv1U/LkKuF2+n2Wr7OGvMpCVwpKk/w1vCc6RarAM5pSkIKCiLLMm9eVjBEiapui/TQIQAuZP9ZQclh/+QlRe95Zw/Xnr2C3RiJJQusisnPjuJbUNVXkDby/WYtDT5bwdaWS4WJu3EaLefgRK+VC0NxMaGtD8W3OoevJUuQmKq4M73KMVBrhJTWwgYricd8vapc0lPn3btne7HaM9bSBZRMaWn5ObLnuG9u0s003tnFnG3c21/maOo7JO6cVm2v+NyJQJlcStdWooFWLVBayzgxJyLt1DLD+/I21IrRDEhsiVXmCyRaljEeShzscrEjwVjMsTi+PLlveDqbuVEe6TCwRjinXveSEh60/xtjfhMxU94fRWSuzIxi0Je4j6nnYI3Z/8DDlnPfvtMcNcFWYgrS4W0WwC4b9LpShV+S/bBLuNU/PNlfOK3h/TzY+6yr1lIAeWkLsr9cGnnF4fGaHjvCJXEaFKgokHTKXuxv37S+FHsai1p0h4vZ6lKqWWi4JFuddQ/7xGN+3y+SNxER0iOhKWtVJ2x1kSElgK6w1Jc68jP5B7Qytxu0V/D0WH2pqUm3q+qjTqGNf12fABMxgDgUgmPe8e8u7dOf2oTZPN2PiaIsrg5Wzz3bMzTZ1uL8aAYzutX8GAb2vaE4X7kcA6N+BzQMRzAJaCIz1O+9C+yvlfzh8t3tK2u0KfQ2oqJtJqa43E5XSMCSTkU5HFiOFXiSf9XhK38Ev"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Enumerate a rank profile using natural-number loops.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
proof_archive 1323 "hVRNi9swEL3nV0xvdiMHeuglsC1socceuhQCIRjJkj+KLLmWxZKWhR5K2R5b6GXP/WX5JTsjf8QO2/YQrBm9J817o4lUObiMm5cQGdjC6dvvGKICVzclbxScvv/qc9urFcCHZtNo7xC6fhFD7g1wuHo1Syd83BC4gQxYbCZi3M4ueYlIsnFTjlyAW350QNcIpEh4DgU82w/wRDLJMiYYP6wkylA8KyHKsfZra/W8dMgh59opWOOqa71adaWyraqD9PeqmYn/shT/huvMa95V1tyFmqKSkPdfYcfAVZ8V7OAKKyQsHtQqp0znyMJdjFcHyjxP+nIS35tu+syOMkiBPA71iiMSvcmtlj0Qw1bllVGgrW2oKEiHBpShBxdpAaV4Ip1BmY3mXmxJKOVQl1ZDHrWm8DqN6fZb2JPcVH06YJiV3BQKb1/jVWs8d40HrKdOJjImVxBoa1Xwhd3X1hs5N9xfvLaHu8smIA5zbWA8/LcNHtenH39CD7ZIiPHZtGMvlPG1anmnEOx72NiJYgJPLRg8j4iVauKU8aZruXHoAzqDEFfVDVijj7CfzmbhSDa8b4Syd7zbZNx1qfP1Oai9ZpgIX/yl3DmbHSa36EH3bgWPZq96tGj+0P/qkGCoVIyWiB4zmgLR6f7nAIl7TJijJ8wgpXyQ+rYy3bFRG6peYBGMSGdhXEqGvyCMvpmt6wN4V5kCKNaKIFQiTWNMizCg8UI7DeZS+XwazwIrthgxD9W/R2/4o8CwohDxw9wh5aOtzI2vzxVNRa4eAQ=="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use one first-round price and carry the two passive populations separately.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
open Live.High
open Matched (income income_eq covers scaleFee)
proof_archive 2327 "lVXNbttGEL77Kea4tBesJbgJIEAtUteCD/0xkBSWYDjEihxaW5HcNbmirJyLoL21h1xyLtD30pNkdpekKcZOWxiQh7Oz8/PNN7MJphArTFNgFRiYwHdKZQGwnMSZLCo0sP/tAynmsCDV65XQGMBkegRQimI9Q4QXZ1BBDnM47qsMqRbwFTl5wCQ0W3VkVqhKzKEyojSyuBtEvCbxjVhm+O/RKThQ1jWWFTCVplgC00KWmNjg1us15AFltAhgRDLzFVYuKaedTGG5IzeyMKUCbavZwk2+ySJV4C19xitR3CEIrbPdVSljhIhiKLIn4RiMkNkrAzqA/R9/Q9Tc91q+f/8nONNIJAl3LiL3bR1XMtegimwHNz/IGsPXMYGS/KyxIEjCc5VlGJvwDZZ5FRJSueZdZfyqVEmYr63bKF/zd1gqH4K+7QevNmkqH7grl3vka5HZsPggYgMZRiqN8B7YcgclBQyOEkeAyjwBet1vOEEVqxxh9AJSkVUIp4Rl3TU1lWVlIu+o+gKNej4ZklzJdwi1Q/Fl29kBsWqY2g5WxskTcvQxIGJ9PRq/ZSM4aVw89nQlaoTLc7J0AF+iSMJYaO/ulJwdqnsFtR4A0k2BDwZ+dR/DlrVX+fn3s9BGJ6gLC7RvgkwjU24ci1wqF5SJFvEaE0+kJg9fWP/gENpeNr0Eevb8MRktdvzyvKco6YeYaBO8K2XybIKWtQ3c3DfYsiPq/nBAWduGxpCngjqO9/zi1pEIi4QI5Ss5GOYVJK5r1P4J/ChMvCJaEpWX6PcIYQ0apt/ALzpcUnlU/jXYSzockazDcccy2hzys1X1nxeHw9Kls4YNbNuk2GreEnHeEpGtFq1ucUhOtp04Ah7DFxePs3X2zapgqSxEdqU05XRCG4hSsE7uN5JypZzcJmlu7d//xbZ02JB+/iguSOwD7YFi3uUZX59sAvLaBa9ikaFNjfnygkYgY9eV/sRYmg72JEwbT4yxLpdnBnDeD9yZL54zXwRB0H8demy3nPQbrLdUPB1X8yd0i27S7MyfunYNCzn0fnHrRL8TE1lHhSoKpAfJPgCt3Nf/JAwNPMVtFFHgNqhWlTSylmYXBC1S//Na8JSVHUwkvqDPiLa2e5nSxoIUKRGKZrykkln3njb88y+c48UTnGum4POgQWhoE1R2/r9tH7SLDtrZ4XMAnefaDZNdqzWcwf73f4ZHIzo6tQcNQoPjMR0TbYfb7qY1o8dMlUR4YZBvCmlemXZvsRllHY64/z/uSePB1mrHgPdGh3cIELZcq619SZ1rsjj6BA=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Sum the nonnegative contributions and bound both table coordinates.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
open Live.High
open Matched (scan5 each scaleFee Calculation Represents eachRep scanRep loopCalc scaleCalc
  eachBound scanBound)
def tariffs (x y : ℕ) : Calculation := fun f =>
  each fun i => each fun j => each fun l =>
    scan5 x fun X => scan5 y fun Y =>
      let v := X + Y
      Up.plus (v 1+1) fun k => Up.plus (v 0+1) fun u =>
        count i j l v k u * cost (bits i j l) X * cost (bits i j l) Y * f (v 4,k+u)
theorem tariffs_rep (x y : ℕ) (e : x+y ≤ 6) :
    Represents (tariffs x y) := by
  unfold tariffs
  refine eachRep fun i => eachRep fun j => eachRep fun l =>
    scanRep x fun X hx => scanRep y fun Y hy =>
      loopCalc _ fun k hk => loopCalc _ fun u hu => ?_
  have S : size (X+Y) ≤ 6 := by rw [plus_size,hx,hy]; exact e
  simp only [size_eq,Pi.add_apply] at S hk hu
  exact scaleCalc _ (Matched.atom ((X+Y) 4,k+u) (by simp only [Pi.add_apply]; omega) (by dsimp; omega))
theorem loopBound (n : ℕ) {u : ℕ → ℚ} {g : ℕ → ℕ} {r : ℚ}
    (h : ∀ i, i < n → u i ≤ (g i:ℚ) * r) :
    (∑ i ∈ range n, u i) ≤ (Up.plus n g:ℚ) * r := by
  rw [Up.plus_eq,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun i hi => h i (mem_range.mp hi)
theorem all_bound (W : Table) (s t : Bool) (x y h d : ℕ) (e : x+y ≤ 6) :
    inverted (pairedFee s t W) (factors x y h d) ≤
      (tariffs x y (endingPrice W h d) : ℚ) * scaleFee x y h d := by
  simp only [inverted,sift,tariffs]
  refine eachBound fun i => eachBound fun j => eachBound fun l =>
    scanBound x fun X hx => scanBound y fun Y hy => ?_
  have S : size (X+Y) ≤ 6 := by rw [plus_size,hx,hy]; exact e
  rw [signed_eq _ _ _ _ _ _ S]
  refine loopBound _ fun k _ => loopBound _ fun u _ => ?_
  have E := tariff s t W (bits i j l) X Y h d k u (count i j l (X+Y) k u)
    (by omega) (by omega)
  rw [hx,hy] at E
  exact E
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Aggregate the exact second-target rank weights before applying the suffix table.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
proof_archive 1416 "jVRNb9pAEL3zK97RFCtKq7SViNJKqdJzRJqEEEXWgsd40WI79hIw517yA3rpub8sv6QzaxZDk6g5IM0+5uPNvAcxJbCq1ElSIbhEH08/f3URVLAcn+a54ccKNdb+qz6+KTNZGGV1nqF/gmSRIcHJlw5AapK6t+Z3+5rtvUyTC1QTlX3EyoFDSWmA2gE3LbB2wMiXAYYsBjJ6iB4n9jDafLEkPU0tLiH0Nc81nHLDue+YYTDAUTjAYbcT886UxTqbnpd6QgiueavL4uCHGhvifVPE7bbnZT4mHsYjhEYhvJLcxBTjGpJZHLznz4eOTSkvae6vGZVUvO2iAbfHqlf31nh6/INPPNXtM6CipIoyy8p4iZrVXHlXLjCuOXWRCSE/mIGSEp2ROzk32VfEA7N/gT1dBPTKpCuvhaBenrTeRb1G6VrQrxE3StUD4YJXq/Sabzzs3fRG3WbDhjnKJW4Ls6giyQjbKF2FaR2m67tj0EpNLIjbVXpeIM9MjVtJiug+PNcHKo4jVRSmvoOyuBAPugrmZUiMigiBsvkcgWdwFProkG/PNGJpfYx8TlP1AtLdKquMicb5Iotf1XXE4UVKZLca73jpNZ119kClZT8FhdIlxd+JcL9RmlkGCS+UlxW2Dd0VN5Z/yRk8adfdVmzNHbmXKxY6v7v8m3BHkmlS5YhuDLVza08uXOoszpdy9iYKN4Pv9v126u6z57gWmj2H9lzXwM991+DPndfgjfeu/uO9q8Z7n9/uPSe/b3Ymdc3KrTg7/zF+hpxRLLTjpk0o5pSpboKz69nWrmedvw=="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Reuse the opening score cache at zero bit separation to add every score bin.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 160000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
open Band (census cachedWord census_congr)
proof_archive 1952 "jVVLb9NAEL7nV8zRVlZR09KCIgJqQ6seUIUKEUlRZG3ttb3BL7ybh4O4oUrcEBJ3Dvyy/BJm13a9TkvbVEpnZuebnce3ExmyNGcxuNQNmefwxE1jBtYYBrD9/tsGS6B0kqaRDV9zFM94Av3Db2CFSst7SxrBS9i3O4AfKy49BJMVeomG9yHNGMoMZcE3DJaw/fEXntsw0Kjy6o9p7sEejEFADjH6DKFKpjENhnBdICZfwacTmni9BuqwL+AYf4xoB+FidTsOmLn2mGEkweMM0iQqqoBZGhUkS1fOhuUpSRPmoKL/x4uI+IxdkDKrWUdWnVtxjz3YNytcoDzGov9A/wj1po9PaFvZozutuO3OwT74NBJsp0UhXTI4H2Gct3zJeueMqm5lVYThjtUIUgcA8BcJW0uYa8VoVAtKRm/OemqqhPtOwgIIF7VkXRfgMRfbg1lYB/sDXVvVhVmd4ykeZtT9zLx3OXfbJZr2/9TZyszwJ02WGS3I+cgw5Ph1LHXmQc49I3MdELv9xAKMq8tpEJ8KiUwjpw0/XJaIhXCESxOwklt+BPWIYXvzq7QNKl9IIMDqFeJQy3Wxu2ytQuN9LFnELKcS+alhZJz1skifzToe80GdiTY/ZcPQNRSwqY8GMKKRu4io5Gmi7kYigA/DV5gBwwendY56o81bWlT6Ql3OWlsnyqeyFNoyNSwbbbmqkQARPoZLdfukO+1eVUasSrI8BusDfosevknJs4i7XBaY0RxvvrQrV3xWF1QqF7DubJg+zpZLUWJsmDSgB2ByFzY1YSZQCbg34AVYl7BnY4N9JT0jWsPPLTn0WNRqetJk9Apdd4vuRm/Qo3o7lMNVhUkoAUOQNOe+37bWPKpett+mlI5CKhzZ3vw0qavoTrMM/dw0CfLjPNDzboLxxxzmjzlEarMznyesvlg74qou6RMaDGodTSGctinXOr6CUPEKXjvteisyqedTTa4W1Q8AiivGg1AS40fKMfawlQ+GfdtYEjbeN9E6ugTUvh8o7wdOTaBKhQqRurPOPw=="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Exchange the two active classes and merge owner counts with a common rank book.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 260000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Live.ScoredOpening (Shape)
open Live.High
open Live (addClass traffic)
proof_archive 2393 "lVbBbtNAEL33K4abDdtIbQWHVgVKadUDBySo1FJZ1sZe21vsjdldJ3HFEVXlBkjc+bZ8CbPrtWMnTSmJ5KzfvBnPvJnsWmdsIlkBVNThjMcs5CKaFAy8c9iHxbffPngKV28mkxyXWYXrc1h8/wM7L/Be4u0pF7Dz3N8C/HhFAyimnfMUgQ8ZLZkP+5bi4p+DAgkFTOGwhfZ2IaG5Yg7fP4RxjS4ZnTI4O8Y47/iUjc4YjUcRLV2EwxW0F6QNAJBUgs01XNsbxYsSJiKv4WrgSo7fno4Uv2GEJ6FgKWRVu/LGNcQsQnkwC29vd9/W5lQI2hxP0FjS6DOL30seDUvs4xvqHGTW45NlliWtydlxD5B4OdI281TyuJe5DYhqP7KA3qObbpCEKh2yL+Qk2NJuRlRERaiqAjwxGI5Bw5O24bC4/WWw9rcdABPlOQhkVsJo8xIWdz+B4/UOFIEEMe6jZAN03cnxWvW4iKtI84lA0SvFReqyGnWGEG0zrjMkfwVWlLo2YWzhVzY8OS9HZV4prDqwpNcmgtRAMWZGgWfosNoolCN0tIySxe0PpAVrpJXwpKjykMYxMd74G8ZcacnHK1Ijy0gdd2KvabtZ0xieGomMkGbZEpJOsH+lh6mZOticRhpMntFEpBJkkpu/E4T4NfL9r6FJd5OXeXDOEo3WorBguJRkRsvQpAreHOoNmjygzrxRp7LZWaQ23pVvNFoCrYDrTshFQf3hxnQCXrqpK9CFTd08UzvPkooUd9j62Y5PLDwewNvUGFwEsIRohbA97nzjNdN2NPAHmNFaYRIUnxPZaUjhyZWjbsckJhEZExo0hT00GGYgsG/TMM+UUYTKFHYPcEb0AcgZXJ10BNkQOnAlqJku0s54MGjx8OTRy7PHNP2mNTUCayp5kii702poCIc9FAcXsblxcz1zJ0GCy0okkzxu2QhIlnDBwA7mEVbGaJTZ9lsPnAJuStpsvm7HezMlNxFehb5vjksjTjfUwT0JeM34hP4gxuUgi/s5F2up3M/71M8n7jVpxnia6cBlabYo+4+8gEu7OUhjbSDvI5OFGiGqeZnziOO+GjZffFbvtF+DtIOW/TcvII/rv5cNXkQeMw7dsdtcXbj1ueip4FxJowZZfUcyz8nuQfEoCLb+Ag=="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Reuse the certified first-round census and exchange the two populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.ScoredOpening (Shape depth)
open Live.ScoredOpening.Collect
open Live.ScoredOpening.Collect.Terms
open Matched (toss tailAt)
open Live (traffic)
local notation "hitMark" => Live.ScoredOpening.Collect.leaf
local notation "XMark" => Live.ScoredOpening.Collect.U
open Live.High
open Matched (scan5 each Calculation census_scan cached_income swap_scan)
open Band (census cachedWord census_congr)
proof_archive 1308 "xZS/btswEMb3PMU3SrAR2ECbwYAbFNk7FCgqIQgEmiJt2hLlkpQjdS4KdOvSN+iT+Ul61B9LKuIhU7SIx/u+uxN/hFIhIZWx7jNzwiKoUCP5jhXOP/6E9HpgGS8z5lShsVpDlhoS6w83gGB818SK4iHaT6Ks1QJcaFtaVM1u5DXdTt3sxL0OyITDyfeKMEPcbX453h4zUgcnLGfLsPEcfJVRYtEnyqFY43TC5Ah4UWpHw+5pqBOZy/CiAYJPzN3mZUYyGl2kXwuTYoHlHSTLrKBlsFHOtvYQ0dj7anccIpB+4nfzw6wM6blxO1EYkcN4Con41oLoKASCVtWsxvnXX9wRlab5iJrXLrCGY0ZJ2cZ0gJuahHQgonKQtLQqP6LQWY3HwTzvTPPzz98dk8Rypp/IYIRUWoAXems+mm2LNegr9uivp/cX+lcl/oLgPvFnMPRrp2hMSLobsxtdmkkqxi5ui0w/sQNPhznv8PglL6ybtzM1qBKleZGLgVVgVusFnfmmRiq4SkVIfaImJt2Wha93x2O3n4NZW/CnC3T7zI4T4KsJyYFrTfELXEstiyztVW/B7RmP/iOuXpzAJ94jCSc14skUL2uivk/XhqUp0c9zSsS+k6gYd6Mi/f/gvzKHaasrKv/joNOFUXpLHf8B"
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check all nine small first-round products against the exact calculation.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Matched (flagged width)
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
proof_archive 13867 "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"
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Combine the packed histogram with the remaining population prices.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Live.High
proof_archive 1455 "jVTNbtNAEL7nKea4S6zQVmoPIRUSSD0hQKoKUhGx1t6xvaqz69gbJy5C4lChckXiwqUXJOC18iTMruPEoSCQDzuzs/PN3zcWUVRiDa9NKSsYn8L65gusP36GJ8bk+0Jn+cM5kJjAKyxVolACS2HcAnKPePsBLqACCyto4DqAA5iQ6Fyd1HhpNWyG17D+9A1OnD4AsILgkqrvCkku0pQinEK6d7++/f7bzQSWStpsenzgc5OozQxYaxu7lH1qhydT5iNzeADHh0dTdjQknXufaibyfK8YdtH5Mhdp7HtDyiWJ5xmi5V2IDOQuDBVzplYoR3FpCmBtLv4dJxO4G4uxdaF6JRAWaql0+rJUMQKzIsrp8OkOs6HkcMldHM4HNkNT4gxKlIsYwyoW/uU2E73NpY2nx+ubr65k//IM0Ud0Lx8COzzx1mk/Es3Fe3aF1CLfSHZpgP2tOtC+y1FDziUmSiPkGNpS6AoYSSYJcQ6PQ95BlGahpWPQ1fh0D4hFDSx0YnLZjvIRFKZSVtXKNryXinYdrdSsAKPzBt50BQbbvAPvHzwXdhSLyoazRb5TCrPcKSYhMaCrUEj5lnAzUSOcUS/ZQdvASS+yrxNwJWLCNDJ0EDszIVeEQOuRy9Dlt52ZZ1loruDdlmjvgZE+3i1U+j/Ua0d7j34sW5HoV84pzUZpHL1I7u0d3ejuxo2dtmzeUeaZqnF0HlPG8kWBmlg5emrynFg7UrrG0rqhFUKR3dFpviEyMZQl1BFTVrDNjPdZNv8Xt9ot7Dbjsg/TUataRNTrOUkmskJpWN/9wHkQi2J999O9om72/w3UEeoDOlIuiSIuQNCuoKMj2/x4whKLPTfkQGZCdVzwgya2qzokIruDyKyN1piGpUozsrm5Ro7Q93N3WI7SPRLzkd+Ldop7ixzuPj74BQ=="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Select the first-round bound by the two active populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
open Matched (flagged width denom detect detect_eq reduce_scale)
proof_archive 1830 "lVTNattAEL7nKeYoEePaaZuDiQtJSQik0EJCnVISsZJG8lJ5V16tFJtS6CGU9FropZdcCk2foPc+ip+kMyv5N20hGLMzs9/MznwzIxGGBisYaBMX0OvD7PorzD59WT23YkzgNRqZSIzBS6FXw32Hv/kIE5i2oAN7JLALS1MnTbbp/PwddlnbArCCgiQFO0CSiTSleH1InT67+dFIe3AlYzu8fNpxLxcjkWVrz3oDks9EmCHJ7DGEmCyUKqdE7xzJCcbtyOgcvBiVHrm4HZ81i5HlaGQhHVUsVfrKyAhhwHF8f8sOURsc1Q8H+h28X7z9ATzSe0s20o1sCrCkHWid+ZQH3EvPG05IdFyxMm0UlwrJC8JIV7W+PdxmksZUmov4QlbYPo0ow/hljoqybz/XWUZVtaWq0FjuUS4k3R8hAic0oGiJiKw2NfVcJjwCr7vbm11/8y/H/KYLPqeuElkj2StNVbkWpMTQwp1aH07JpyjDwsKYJB1aIRXMbu9w3IpEPrv9ySjiyzlNgKpFwpkreOsCtupmBDgGr5mMwGDu4MQlmSnKBXngRHDPYlkFGQZ86CRQWilMAyPTId1xp0Jdqphy5JLntHNPwinkupBWVtJOfb9tjVBF3R0iqYwwKCKRYT0jzivw3eSFkniNHzZ6MnFN3IPurhtpAvUp6uzmjsB9nkEaLwUdLisrcI6vt8Rd3SP7L9DuTo2NiiWsBqWo0OiS7R6hfRdgPtF1QQ8c6WOST8s818YWMG4GqqZvSFcGM2GlVtAFASHh98mY67xszIIu+quG0C3iwToq3EQJRtUTL+wZDWHHzTDC7hMo/KVsSc5QVFi4G9YpDTgSTEaHmf//aDc9Zrq9zee9jaybOLCB3PE3DI/95X6UKtFZ3DDP+5Jn0tKpcGKhgv6zZrppnJEbM4Bjatk+HEDV7tJ/Z9MHycclMqSi4ZAfcp+EZQZBpkUMwoF42dw121pHUrWLchSUinYo0aW5IHLhcBnuvPkerTNRFwN6hKlYYt/cx4b/wp6w2e1dgqap8ZwieHOov8g2N5p20jIJLrsTd1OTdFLvbvNBYrocYzySQfPjqLgS11/h7/evJk5UrFG9ejXfn3XAHw=="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Dispatch the three population ranges of the common second-target calculation.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
proof_archive 1037 "ZVM9j9NAEO35Fa+0dcFKDumKiKMAXXRIFEhwIAWdrEm8tpdsdsN67diH6NAJOhrqa5CAX0DPT/EvYdYx+Tpt4dmZN29m3qwTkWImlRIJggxjvDU2KUIEV2y3n7+zVcCx/dQYxZcpm69yIRzbNRrcIEfyHzo+fwDIFEM8Ro32y8/OajqrPmlObtB+/YEzuFxoFEtSChmu4AtMsWVjDqEK4Yl2SaPTTZYim4n7OZuMUs9pteJJptycTw07Pk40Viz7MWOzwMftpJ8Q8H2MN8LKVHJqFnJ9HA56yXbhSCdSZ/jA1V+StCKJ2Gcdgue6MnIuogkVLnpGNomWJDUDp2Fk0lTYnjJnGisUOWk0RiDMjtQddzhyr9eG44ESlPpRw63pm1mTWvQCnB00EnpGTMgrMeTDsnV8wETWDKpI9ZZj/qBf+m4Bwcqsyr47wjA8cMzY0bPhCDnCQxwhjxCnx45HoX8smDVMaWbOq9Xe/crVIPanvfvto++N1NxgzpicKoEL73whKxHtuGJlKAExxK7xrgt6z2AidVSUy7jUsopTU9prlhUXjCt1alTSvwW+FyslHX+1qB0qnD/pptxrqh7kzUD0PVVdVNQ05707S7rg9bJ2l/zQ8hp5w7o2MEuRUehlDaMO1CsXdG/eP0Cz2Moeb8+GQOxRhHsN/v3T1+1+AU+yKcssm6hXgJIkpqIw83vbHLS335Cr670BeER1yPMP"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check every small cell of the RR rank product.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
proof_archive 33103 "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"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check every small cell of the SS rank product.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
proof_archive 33057 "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"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check every small cell of the RS rank product.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
proof_archive 52512 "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"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Check every small cell of the WW rank product.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
proof_archive 33100 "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"
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Use symmetry of the two direct classes to avoid duplicate cells.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Matched
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
proof_archive 1954 "jVXNbtNAEL7nKeZoqyFKQfRQkh5AqsoNNYRKqSDaxON41Y039a6TuCcOqCo3hMQbIPEI3HmUPAmzP3ZtN1WrHDI7O/vNzDc/jjAGmUWYYQRBDMew+/YLdrc/9/2HEGyhgBtnFcLxEHgMW9h9/01qnWAK5mgsUCikQ0HHm05EPuYJzq8wuiBfit77/yHEeQpjUKD9w+FJBwzqGIZweGRBSWFVyrkISNROLAOfywhHo7prozkfOf+hBbDq2ltvUXtTRzs/dzfm7YPLiwt32SEgmeGyvJzKKwjGJTuByfOtlCJ8mlgbYUDPyezuq0PvQh8Ghl2yMVJhpZJtKx8UBzf2fGTOFgQgYxqV5VT57GLBFguKfViVZ3f3p5IHsOGRTr687vswGjUOki2JNhJzKPyhoAOSXAuB+sG+1yzjcfxYBCWP9UjauvuITIfMCoKdFdM5U5SXNE4dB6T+9xeyDVx6gC6PpytJNt3d7Q/HwxSvYVr74WfXDFs210B8Oy3lSJlJQAeZsDWCIEfFwbYi2EYCcokLZiFaflNckF+1YavHnYv9zgvjPyjBQxBVX62RqOTUWBs/Np+8ojVOniSe6kw2psklZtLK01iK5rs6rTmBu5FzFKh8pjSMbbzOQsHgzYmXtZUVX65ApqKASyJAZzl2Tbv3YkYDQ7k7FV1ZhcudoH369yPjaFhlUsbl2NUCr4r8VE1LYh3QaD/Qs0rrivusWrad2oXjSyqek/HoYaA+X99UeZeGARu+80Yf7YUtV1QFa3bwkmmqf2Tz5UK02qjqurmkvoNgQiyNEkRNo35GstIsjXi6gGvqlA+Mk9Me6TINwft0Lfkce6dM6d47lkW9JeMpGU7CnoxjzPxmSQgmQ8E0lykcAoOZXZO6WpRugzD9cSPpPhDIzJdAhZVogtkwceW7/KgRSGgQ4dR0Gy2pvqmuL9Ip35LRmgkvacIPSjoc1ASClVzlPjgG/bChmIFfjzaRhuUhvICWZcviZVvxKjRfTzOAtg6meK1Zn8AZJCawzn8="
end Matched
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Apply the nine certified cells to any pair of aligned populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Live (population Pop portion nextState)
open Invoice.Fast (Sheet)
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 960000
attribute [local instance 10] Classical.propDecidable
namespace Twin
variable {q U : ℕ} {a b : Marks q} {s t : Bool}
proof_archive 779 "bVLLTsMwELz3K+boSAiVhzhUKlI5VL1TkQNClZNsSFQ3Tm23Se4IiRsX/oAv65ewMX0loByynh3P7I6cUIo4o3hJSahNYiFqNBhh9/YVYDRGnqLG7uObQZdRgVgnNJ2iJQ1BytIBaRgbDpijDa2wJZOnOSWLyouO8LQHumZsEDUDIC+c0V40q5E1IMY2RapVl8+oLVXu+F9Q7aAxvucaMBWed++fMNKRXdDaS9GL71EtY4fSaJ0eB/910TCp8l5/1Wwly4uOZLugiPjWil5l8J+2j6AVzs6Z3uR0HCSc+Eo63ivx++dK9WI5phhrzhEi5PzmMlIUQMy4ftyUpTbOYg0LhzDws4iMW4aUdLkucAWJiPkTBktdbvaw5Mb4HIgwZNZDlxX1WbJljbyNdPNK85oilTHh7hY2ONWOa0VyS9Z32jOPgalsH8qQP35JXgWY5jUll1up9pVjVXHIJYTou4ve0HsZ9JjXQQ+4CYJTzAu97D/NEDNkmOBh8AM="
end Twin
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
