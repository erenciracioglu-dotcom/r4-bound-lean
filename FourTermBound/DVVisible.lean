module

public import FourTermBound.DVRectangle
public import FourTermBound.DVCommonQ

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open DK
variable {d D : ℕ} {I : Box} {U : Fiber I d} {r : Pt d}
variable {R L T η : ℝ} {m : Fin I.n → ℕ}

def mixed (U : Fiber I d) (r : Pt d) (i j : Fin I.n) :=
  rowValue r (fun k => hessian (U.C k) i j)

lemma mixed_distance {h K : ℝ} {q : ℕ} {b : ℤ}
    (hD : 0 < D) (hq : 0 < q) (hL : 0 ≤ L) (i j : Fin I.n)
    (hi : (I.H i:ℝ) ≤ L*m i) (hj : (I.H j:ℝ) ≤ L*m j)
    (he : (m i:ℝ)*m j*|q*(h/D)-b| ≤ K) :
    |h - (↑(b*D:ℤ):ℝ)/q| ≤ D*L^2*K / (I.H i * (I.H j:ℝ)) := by
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have h₁ : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have h₂ : 0 < (I.H j:ℝ) := by exact_mod_cast I.pos j
  have eq : h - (↑(b*D:ℤ):ℝ)/q = D*(q*(h/D)-b)/q := by
    rw [Int.cast_mul,Int.cast_natCast]
    field_simp
  rw [eq,abs_div,abs_of_pos hq₀,abs_mul,abs_of_pos hd]
  apply le_trans (div_le_self (by positivity) (by exact_mod_cast hq : (1:ℝ) ≤ q))
  rw [le_div_iff₀ (mul_pos h₁ h₂)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hi hj h₂.le (by positivity)) (by positivity))
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ (D:ℝ)*L^2 by positivity) using 1
  ring

lemma to_coeff (_hR : 1 ≤ R) {K : ℝ} (i j : Fin I.n)
    (he : ∃ (q : ℕ) (b : ℤ), 0 < q ∧ (q:ℝ) ≤ 2*R ∧
      |mixed U r i j - (b:ℝ)/q| ≤ K) :
    ∃ (q : ℕ) (b : ℤ), 0 < q ∧ (q:ℝ) ≤ 4*R ∧
      |rowValue r (fun k => (U.C k).coeff i j) - (b:ℝ)/q| ≤ K := by
  obtain ⟨q,b,hq,hr,h⟩ := he
  by_cases hij : i = j
  · subst j
    refine ⟨2*q,b,by omega,?_,?_⟩
    · rw [Nat.cast_mul,Nat.cast_ofNat]
      linarith only [hr]
    have eq : rowValue r (fun k => (U.C k).coeff i i) - (b:ℝ)/(↑(2*q:ℕ):ℝ) =
        (mixed U r i i - (b:ℝ)/q)/2 := by
      simp only [rowValue,Quad.coeff,ite_true,mixed,hessian,mul_add,sum_add_distrib,
        Nat.cast_mul,Nat.cast_ofNat]
      ring
    rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans h
  · refine ⟨q,b,hq,by linarith only [hr,_hR],?_⟩
    simpa only [mixed,Quad.coeff,hessian,ite_eq_right hij] using h

/-- A single pair of rows works for every choice of the pure factors.
In particular, the pair can be fixed before sampling the initial matrix. -/
theorem visible (hD : 0 < D) (hR : 1 ≤ R) (hL : 0 ≤ L)
    (hm : ∀ i, R^3 ≤ m i) (hl : ∀ i, (I.H i:ℝ) ≤ L*m i)
    (hk : (4*R)^(I.n^2) ≤ T) (hk' : (D:ℝ)*L^2*R^3 ≤ T)
    (hη : 0 < η) (he : 200/R ≤ (η/2)^2)
    (h : Ranked U T) (hr : smallRow r T) (hz : ∃ z, U.W.mem z ∧ rowValue r z ≠ 0) :
    ∃ i j : Fin I.n, ∀ α β : ℕ → ℂ, (∀ y, ‖α y‖ ≤ 1) → (∀ z, ‖β z‖ ≤ 1) →
      ‖cavg (range (m i)) (fun y => cavg (range (m j))
        (rectangle (mixed U r i j / D) α β y))‖ ≤ η/2 := by
  by_contra! neg
  apply h.test r hr hz
  have hs (i j : Fin I.n) : ∃ (q : ℕ) (b : ℤ), 0 < q ∧ (q:ℝ) ≤ 4*R ∧
      |rowValue r (fun k => (U.C k).coeff i j) - (b:ℝ)/q| ≤
        T / (I.H i * (I.H j:ℝ)) := by
    apply to_coeff hR i j
    obtain ⟨α,β,ha,hb,hu⟩ := neg i j
    have hn := (le_self_pow₀ hR (by decide : (3:ℕ) ≠ 0)).trans (hm j)
    obtain ⟨q,b,hq,hq',ht⟩ := rectangle_inverse hR (hm i) hn ha hb
      (he.trans (pow_le_pow_left₀ (by positivity) hu.le 2))
    refine ⟨q,b*D,hq,hq',?_⟩
    apply (mixed_distance hD hq hL i j (hl i) (hl j) ht).trans
    exact div_le_div_of_nonneg_right hk' (by positivity)
  choose q b hq hq' hb using hs
  obtain ⟨p,A,hp,hp',ha⟩ := common q b hq hq'
  refine ⟨p,hp,hp'.trans hk,fun i j _ => ⟨A i j,?_⟩⟩
  rw [ha]
  exact hb i j

end DM
end FourTerm
