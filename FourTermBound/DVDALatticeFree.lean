module

public import FourTermBound.DVDDParity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Lattice
open DD.Binary
variable {d k m n q : ℕ} {u v : Pt k} {p p' : Pt (d+1)}
  {Y : Fin k → Pt n} {ω : Fin k → ℝ} {F : Pt n → ℝ → Prop}
  {w r s : ℝ} {θ : Fin d → ℝ}

def blend (Y : Fin k → Pt n) (v : Pt k) : Pt n :=
  fun j => ∑ i, v i * Y i j

lemma blend_sub (Y : Fin k → Pt n) (u v : Pt k) :
    blend Y (u-v) = blend Y u - blend Y v := by
  ext j
  simp only [blend,Pi.sub_apply,sub_mul,sum_sub_distrib]

lemma even_relation (h : Free F Y ω) (hv : blend Y v = 0) (i : Fin k) :
    (2:ℤ) ∣ v i := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  apply Fintype.linearIndependent_iff.mp h.independent (fun j => (v j:ZMod 2)) _ i
  change (∑ l : Fin k, (v l:ZMod 2) • (fun j : Fin n => (Y l j:ZMod 2))) =
    (0 : Fin n → ZMod 2)
  ext j
  rw [Finset.sum_apply]
  have ht := congrArg (fun x : ℤ => (x : ZMod 2)) (congrFun hv j)
  simpa only [blend,Int.cast_sum,Int.cast_mul,Pi.zero_apply,Int.cast_zero,
    Pi.smul_apply,smul_eq_mul] using ht

lemma halve_relation (h : Free F Y ω) (hv : blend Y v = 0) :
    ∃ u : Pt k, blend Y u = 0 ∧ ∀ i, v i = 2*u i := by
  choose u hu using even_relation h hv
  refine ⟨u,?_,hu⟩
  ext j
  have ht := congrFun hv j
  simp only [blend,hu,Pi.zero_apply,mul_assoc,← mul_sum] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by decide)

lemma free_relation (h : Free F Y ω) (hv : blend Y v = 0) (i : Fin k) : v i = 0 := by
  generalize he : (v i).natAbs = m
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_contra hn
    obtain ⟨u,hz,hu⟩ := halve_relation h hv
    have hl : (u i).natAbs < m := by
      have hp : 0 < m := (Int.natAbs_pos.mpr hn).trans_eq he
      rw [hu,Int.natAbs_mul] at he
      change 2*(u i).natAbs = m at he
      omega
    exact hn (by rw [hu,ih _ hl hz rfl,mul_zero])

lemma free (h : Free F Y ω) : Function.Injective (blend Y) := by
  intro u v he
  have ht : blend Y (u-v) = 0 := by rw [blend_sub,he,sub_self]
  exact sub_eq_zero.mp (funext (free_relation h ht))

end DA.Lattice
end FourTerm
