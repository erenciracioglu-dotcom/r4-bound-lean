module

public import FourTermBound.DVDELinearControl

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH
namespace Control
variable {z w : Pt I.n} {h : Pt I.n → ℝ} {U : Line I.n d}

def bil (h : Pt n → ℝ) (z w : Pt n) := h (z+w) - h z - (h w-h 0)

lemma bil.symm (h : Pt n → ℝ) (z w : Pt n) : bil h z w = bil h w z := by
  rw [bil,bil,add_comm z w]
  ring

lemma bil.lin (hh : Quadratic h) (w : Pt I.n) : Affine (fun z => bil h z w) :=
  (hh.derivative w).sub (Affine.const _)

lemma bil.add (hh : Quadratic h) (z w v : Pt I.n) :
    bil h (z+w) v = bil h z v + bil h w v := by
  have he := increment (bil.lin hh v) w z
  have h₀ : bil h 0 v = 0 := by simp [bil]
  linarith only [he,h₀]

lemma bil.diff (hh : Quadratic h) (h₀ : h 0 = 0) (he : ∀ z, h (-z) = h z)
    (z w : Pt I.n) : bil h (z-w) (z+w) = 2*(h z-h w) := by
  have hd (x : Pt I.n) : bil h x x = 2*h x := by
    have ha := bil.add hh (-x) x x
    have hz : bil h 0 x = 0 := by simp [bil]
    rw [neg_add_cancel,hz] at ha
    conv_rhs at ha => lhs; rw [bil,neg_add_cancel,he,h₀]
    linarith only [ha]
  have ha := bil.add hh (z-w) w (z+w)
  rw [sub_add_cancel,bil.symm h z (z+w),bil.symm h w (z+w),
    bil.add hh z w z,bil.add hh z w w,hd,hd,bil.symm h w z] at ha
  linarith only [ha]

lemma slow_quad (hI : ∀ i, 8 ≤ I.H i) (hh : Quadratic h) (h₀ : h 0 = 0)
    (he : ∀ z, h (-z) = h z) (hs : ∀ z ∈ I.sites, |h z| ≤ exp L) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hz : Sized I r (z-w)) (hw : Sized I a (z+w)) :
    |h z-h w| ≤ I.n*(8*(I.n*(8*(3*exp L)*a))*r) := by
  have ht (i j : Fin I.n) : |bil h (arm I i) (arm I j)| ≤ 3*exp L := by
    rw [bil,h₀,sub_zero]
    apply (abs_sub _ _).trans
    linarith only [hs _ (sum_site hI i j),hs _ (arm_site hI i),hs _ (arm_site hI j),
      abs_sub (h (arm I i+arm I j)) (h (arm I i))]
  have hv (i : Fin I.n) : |bil h (arm I i) (z+w)| ≤ I.n*(8*(3*exp L)*a) := by
    rw [bil.symm]
    exact linear (h:=fun v => bil h v (arm I i)) hI (bil.lin hh (arm I i)) (by simp [bil]) ha (fun j => ht j i) hw
  have h₁ := linear hI (bil.lin hh (z+w)) (by simp [bil]) hr hv hz
  rw [bil.diff hh h₀ he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
  linarith only [h₁,abs_nonneg (h z-h w)]

end Control

end DE
end FourTerm
