module

public import FourTermBound.DVXAtlasContacts
public import FourTermBound.DVXPowers

@[expose] public section

/-!
# The final step, layer B: a choice of the scales and its sizes

Written by Claude (step C7 for `SampleContacts`).

The free scales of `FinalScales` are chosen as explicit expressions in two
numbers: `β` (in the application the budget `budget p w`) and `b` (in the
application `B p`). Each scale is the sum of its lower bounds in `FinalSizes`,
so those conditions hold by the definition; the only scales that are plain
powers of `β` are `cBm β = β^7501` and `cBx β = β^10501400006`, the second
because its fifth power has to be above a product of earlier scales.

For `100 ≤ β` and `0 ≤ b ≤ β` every scale is at most an explicit power of `β`
(`c*_pw`); the largest, `cRg`, is at most `β^3780504003950`. The exponents are
checked by Lean. This file contains no statement about the problem itself.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

/-- The scale of section two. -/
def cBm (β : ℝ) : ℝ := β^7501

/-- The bound for the dimension of the partners. -/
def cFm (β : ℝ) : ℝ := ((cBm β)^35)^320

def cLw (β b : ℝ) : ℝ := 2*(cBm β)^52500 + cFm β + b

def cBc (β b : ℝ) : ℝ :=
  cLw β b + (7*(b + cFm β)+4)*(cLw β b + cLw β b) + (12*b+9)*cLw β b

/-- The exponent of the lower bound for the probability. -/
def cW (β b : ℝ) : ℝ := b^5 + listCost ((cBm β)^35) + b*(b + cFm β)^2*(3*cLw β b)

def cCc (β b : ℝ) : ℝ := 9*cBc β b + b*(9*cBc β b) + 10 + b + cW β b

def cL2 (β b : ℝ) : ℝ := 2*(cCc β b + 1) + (4*b + b^10) + cFm β

def cBs (β b : ℝ) : ℝ :=
  (cL2 β b + (2*cFm β*cL2 β b + 22*cL2 β b)) +
    (4*cFm β*cL2 β b + cFm β*(b*(7*cL2 β b))) + cCc β b

def cHt (β b : ℝ) : ℝ := 16*cBs β b + cCc β b

def cBt (β b : ℝ) : ℝ := (4*b+2)*cHt β b + b + cHt β b

/-- The threshold for the length of the kept variables. -/
def cTau (β b : ℝ) : ℝ := 2*(cBm β)^7000000 + b + 8*cBc β b + 6*cBs β b + 1

def cLz (β b : ℝ) : ℝ := cTau β b + 2*b + 1

/-- The bound for the dimension of the frozen problem. -/
def cDm (b : ℝ) : ℝ := b + b*(b + 1)

def cBd (β b : ℝ) : ℝ := 8*(cBt β b + cLz β b) + cDm b + b^5

def cBx (β : ℝ) : ℝ := β^10501400006

def cHh (β b : ℝ) : ℝ := (cBx β)^5 + 8*cBd β b

def cRm (β b : ℝ) : ℝ := 1000*cHh β b*cBx β

/-- The accuracy of the partner models. -/
def cG (β b : ℝ) : ℝ := 505*cHh β b*cBx β + (cBx β)^5 + cW β b + 600

/-- The slice scale of the partner models. -/
def cSl (β b : ℝ) : ℝ := cTau β b + b + cRm β b + cG β b + β^23 + 100

def cKap (β b : ℝ) : ℝ := β^5*cSl β b

/-- The logarithm of the size of the lists of the partner models. -/
def cLc (β b : ℝ) : ℝ := 2*(cKap β b)^60 + 3

/-- The logarithm of the bound for the moduli. -/
def cLq (β b : ℝ) : ℝ := 2*cLc β b + (cBx β)^5 + b + 272

def cLs (β b : ℝ) : ℝ := cRm β b + 4*(cLq β b + 1) + b + 16

def cRg (β b : ℝ) : ℝ :=
  cLz β b + cBt β b +
    (cBd β b + (11*(12*cBd β b) +
      (2*cDm b*(11*(12*cBd β b)) + (3*cLs β b + cLz β b + 1)) + 1)) +
    (2*cBt β b + 2*cLz β b)

/-- The lower bound for the probability before the loss of the partners. -/
def cGain (β b : ℝ) : ℝ :=
  (DI.threshold b - 2 * exp (-((cBm β)^2/2))) * exp (-(listCost ((cBm β)^35))) / 2 *
    exp (-(b*(b + (cBm β^35)^320)^2*(3*cLw β b))) / 2

/-- The choice of the scales of the final step. -/
def finalChoice (β b : ℝ) : FinalScales where
  tau := cTau β b
  bm := cBm β
  Lw := cLw β b
  Bc := cBc β b
  Cc := cCc β b
  L2 := cL2 β b
  Bs := cBs β b
  Ht := cHt β b
  Bt := cBt β b
  Lz := cLz β b
  Bd := cBd β b
  bx := cBx β
  Hh := cHh β b
  rm := cRm β b
  bs := cSl β b
  g := cG β b
  Ls := cLs β b
  Rg := cRg β b
  H1 := 8*(cRg β b + 1)
  H2 := 8*(8*(cRg β b + 1))
  c3 := cGain β b
  LN := cLc β b + 1
  Nm := ⌈exp (cLc β b)⌉₊
  Mq := ⌈exp (cLq β b)⌉₊

section sizes
variable {β b : ℝ}

lemma cBm_pw (hβ : 100 ≤ β) : Pw β 7501 (cBm β) := Pw.self_pow hβ 7501

lemma cFm_pw (hβ : 100 ≤ β) : Pw β 84011200 (cFm β) := by
  unfold cFm
  exact (((cBm_pw hβ).pow 35).pow 320).mono hβ (by decide)

lemma cLw_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 393802510 (cLw β b) := by
  unfold cLw
  exact ((((Pw.n1 hβ).mul ((cBm_pw hβ).pow 52500)).add hβ (cFm_pw hβ)).add hβ
    (Pw.of_le hb0 hb)).mono hβ (by decide)

lemma cBc_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 477813730 (cBc β b) := by
  have hLw := cLw_pw hβ hb0 hb
  have hFm := cFm_pw hβ
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cBc
  exact ((hLw.add hβ ((((Pw.n1 hβ).mul (hbb.add hβ hFm)).add hβ (Pw.n1 hβ)).mul
    (hLw.add hβ hLw))).add hβ ((((Pw.n1 hβ).mul hbb).add hβ (Pw.n1 hβ)).mul hLw)).mono hβ
    (by decide)

lemma cW_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 561824950 (cW β b) := by
  have hLw := cLw_pw hβ hb0 hb
  have hFm := cFm_pw hβ
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cW listCost
  exact (((hbb.pow 5).add hβ (((cBm_pw hβ).pow 35).pow 1000)).add hβ
    ((hbb.mul ((hbb.add hβ hFm).pow 2)).mul ((Pw.n1 hβ).mul hLw))).mono hβ (by decide)

lemma cCc_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 561824960 (cCc β b) := by
  have hBc := cBc_pw hβ hb0 hb
  have hW := cW_pw hβ hb0 hb
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cCc
  exact ((((((Pw.n1 hβ).mul hBc).add hβ (hbb.mul ((Pw.n1 hβ).mul hBc))).add hβ
    (Pw.n1 hβ)).add hβ hbb).add hβ hW).mono hβ (by decide)

lemma cL2_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 561824970 (cL2 β b) := by
  have hCc := cCc_pw hβ hb0 hb
  have hFm := cFm_pw hβ
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cL2
  exact ((((Pw.n1 hβ).mul (hCc.add hβ (Pw.n1 hβ))).add hβ
    (((Pw.n1 hβ).mul hbb).add hβ (hbb.pow 10))).add hβ hFm).mono hβ (by decide)

lemma cBs_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 645836200 (cBs β b) := by
  have hL2 := cL2_pw hβ hb0 hb
  have hCc := cCc_pw hβ hb0 hb
  have hFm := cFm_pw hβ
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cBs
  exact (((hL2.add hβ ((((Pw.n1 hβ).mul hFm).mul hL2).add hβ ((Pw.n1 hβ).mul hL2))).add hβ
    ((((Pw.n1 hβ).mul hFm).mul hL2).add hβ (hFm.mul (hbb.mul ((Pw.n1 hβ).mul hL2))))).add hβ
    hCc).mono hβ (by decide)

lemma cHt_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 645836210 (cHt β b) := by
  unfold cHt
  exact (((Pw.n1 hβ).mul (cBs_pw hβ hb0 hb)).add hβ (cCc_pw hβ hb0 hb)).mono hβ (by decide)

lemma cBt_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 645836220 (cBt β b) := by
  have hHt := cHt_pw hβ hb0 hb
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cBt
  exact ((((((Pw.n1 hβ).mul hbb).add hβ (Pw.n1 hβ)).mul hHt).add hβ hbb).add hβ hHt).mono hβ
    (by decide)

lemma cTau_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 52507000010 (cTau β b) := by
  have hBc := cBc_pw hβ hb0 hb
  have hBs := cBs_pw hβ hb0 hb
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cTau
  exact ((((((Pw.n1 hβ).mul ((cBm_pw hβ).pow 7000000)).add hβ hbb).add hβ
    ((Pw.n1 hβ).mul hBc)).add hβ ((Pw.n1 hβ).mul hBs)).add hβ (Pw.n1 hβ)).mono hβ (by decide)

lemma cLz_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 52507000015 (cLz β b) := by
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cLz
  exact (((cTau_pw hβ hb0 hb).add hβ ((Pw.n1 hβ).mul hbb)).add hβ (Pw.n1 hβ)).mono hβ
    (by decide)

lemma cDm_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 4 (cDm b) := by
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cDm
  exact (hbb.add hβ (hbb.mul (hbb.add hβ (Pw.n1 hβ)))).mono hβ (by decide)

lemma cBd_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 52507000020 (cBd β b) := by
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cBd
  exact ((((Pw.n1 hβ).mul ((cBt_pw hβ hb0 hb).add hβ (cLz_pw hβ hb0 hb))).add hβ
    (cDm_pw hβ hb0 hb)).add hβ (hbb.pow 5)).mono hβ (by decide)

lemma cBx_pw (hβ : 100 ≤ β) : Pw β 10501400006 (cBx β) := Pw.self_pow hβ 10501400006

lemma cHh_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 52507000035 (cHh β b) := by
  unfold cHh
  exact (((cBx_pw hβ).pow 5).add hβ ((Pw.n1 hβ).mul (cBd_pw hβ hb0 hb))).mono hβ (by decide)

lemma cRm_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 63008400045 (cRm β b) := by
  unfold cRm
  exact (((Pw.n2 hβ).mul (cHh_pw hβ hb0 hb)).mul (cBx_pw hβ)).mono hβ (by decide)

lemma cG_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 63008400050 (cG β b) := by
  unfold cG
  exact ((((((Pw.n2 hβ).mul (cHh_pw hβ hb0 hb)).mul (cBx_pw hβ)).add hβ
    ((cBx_pw hβ).pow 5)).add hβ (cW_pw hβ hb0 hb)).add hβ (Pw.n2 hβ)).mono hβ (by decide)

lemma cSl_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 63008400060 (cSl β b) := by
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cSl
  exact ((((((cTau_pw hβ hb0 hb).add hβ hbb).add hβ (cRm_pw hβ hb0 hb)).add hβ
    (cG_pw hβ hb0 hb)).add hβ (Pw.self_pow hβ 23)).add hβ (Pw.n1 hβ)).mono hβ (by decide)

lemma cKap_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 63008400065 (cKap β b) := by
  unfold cKap
  exact ((Pw.self_pow hβ 5).mul (cSl_pw hβ hb0 hb)).mono hβ (by decide)

lemma cLc_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 3780504003910 (cLc β b) := by
  unfold cLc
  exact (((Pw.n1 hβ).mul ((cKap_pw hβ hb0 hb).pow 60)).add hβ (Pw.n1 hβ)).mono hβ (by decide)

lemma cLq_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 3780504003920 (cLq β b) := by
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cLq
  exact (((((Pw.n1 hβ).mul (cLc_pw hβ hb0 hb)).add hβ ((cBx_pw hβ).pow 5)).add hβ hbb).add hβ
    (Pw.n2 hβ)).mono hβ (by decide)

lemma cLs_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 3780504003930 (cLs β b) := by
  have hbb : Pw β 1 b := Pw.of_le hb0 hb
  unfold cLs
  exact ((((cRm_pw hβ hb0 hb).add hβ ((Pw.n1 hβ).mul ((cLq_pw hβ hb0 hb).add hβ
    (Pw.n1 hβ)))).add hβ hbb).add hβ (Pw.n1 hβ)).mono hβ (by decide)

lemma cRg_pw (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) : Pw β 3780504003950 (cRg β b) := by
  have hLz := cLz_pw hβ hb0 hb
  have hBt := cBt_pw hβ hb0 hb
  have hBd := cBd_pw hβ hb0 hb
  have hDm := cDm_pw hβ hb0 hb
  have hLs := cLs_pw hβ hb0 hb
  unfold cRg
  exact (((hLz.add hβ hBt).add hβ (hBd.add hβ ((((Pw.n1 hβ).mul ((Pw.n1 hβ).mul hBd)).add hβ
    ((((Pw.n1 hβ).mul hDm).mul ((Pw.n1 hβ).mul ((Pw.n1 hβ).mul hBd))).add hβ
      ((((Pw.n1 hβ).mul hLs).add hβ hLz).add hβ (Pw.n1 hβ)))).add hβ (Pw.n1 hβ)))).add hβ
    (((Pw.n1 hβ).mul hBt).add hβ ((Pw.n1 hβ).mul hLz))).mono hβ (by decide)

end sizes

end DX
end FourTerm
