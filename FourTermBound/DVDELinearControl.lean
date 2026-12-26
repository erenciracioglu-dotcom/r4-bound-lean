module

public import FourTermBound.DVSlowAt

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

def Sized (I : Box) (r : ℝ) (z : Pt I.n) := ∀ i, |(z i:ℝ)| ≤ r*I.H i

def arm (I : Box) (i : Fin I.n) := (I.H i/4) • axis i

variable (hI : ∀ i, 8 ≤ I.H i)
include hI

omit hI in
lemma arm_bound (i j : Fin I.n) : 0 ≤ arm I i j ∧ 4*arm I i j ≤ I.H j := by
  by_cases e : i = j
  · subst i
    simp [arm,axis]
    omega
  simp [arm,axis,Ne.symm e]

lemma arm_site (i : Fin I.n) : arm I i ∈ I.sites := by
  rw [I.mem]
  intro j
  have ht := arm_bound (I:=I) i j
  have := hI j
  omega

lemma sum_site (i j : Fin I.n) : arm I i + arm I j ∈ I.sites := by
  rw [I.mem]
  intro l
  rw [Pi.add_apply]
  have h₁ := arm_bound (I:=I) i l
  have h₂ := arm_bound (I:=I) j l
  have := hI l
  omega

lemma linear (hh : Affine h) (h₀ : h 0 = 0) (hr : 0 ≤ r)
    (hc : ∀ i, |h (arm I i)| ≤ a) (hz : Sized I r z) :
    |h z| ≤ I.n*(8*a*r) := by
  obtain ⟨c,v,rfl⟩ := hh
  simp [form] at h₀
  subst c
  have he (i : Fin I.n) : |v i| * (I.H i:ℝ) ≤ 8*a := by
    have ht := hc i
    have eval (t : ℕ) : |form 0 v (t • axis i)| = |v i| * (t:ℝ) := by
      simp [form,axis,Pi.single_apply,mul_ite,abs_mul]
    rw [arm,eval] at ht
    have hp : (I.H i:ℝ) ≤ 8*((I.H i/4:ℕ):ℝ) := by
      have := hI i
      exact_mod_cast (show I.H i ≤ 8*(I.H i/4) by omega)
    apply (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans
    linarith only [ht]
  have hs (i : Fin I.n) : |v i * z i| ≤ 8*a*r := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)).trans
    rw [mul_comm r,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he i) hr
  rw [form,zero_add]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_sum (s:=univ) fun i _ => hs i

lemma slow_line (hs : Slow I L U) (hr : 0 ≤ r) (hz : Sized I r z) :
    Bounded (U z) (I.n*(8*exp L*r)) := by
  intro i
  exact linear hI (line_affine U i) (by simp) hr
    (fun j => hs _ (arm_site hI j) i) hz

end Control

end DE
end FourTerm
