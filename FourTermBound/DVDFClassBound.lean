module

public import FourTermBound.DVDFMove
public import FourTermBound.DVDFRoots

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Paths
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r : ℝ}
  {L : Finset (Pt n)} {f g : Pt n → ℝ} {x y : Pt n}
  {T : Finset (Pt m)} {z w : Pt m} {V W : Slopes n m}
  {R H : Finset (Slopes n m)} {U : Fin n → ℕ}


lemma pairing_eq (L : Finset (Pt n)) (f : Pt n → ℝ) (R : Finset (Slopes n m)) (z : Pt m) :
    pairing L f R z = avg L (fun x => f x*atSlope R f z x) := by
  unfold pairing cov
  rw [avg.commute]
  exact avg.congr fun _ _ => avg.mul _ _ _

lemma Off.class_bound {α : Type} [DecidableEq α] (h : Off L f)
    (hl : L.Nonempty) (hs : H ⊆ R) (key : Pt n → α) (hp : 0 ≤ ε)
    (he : ∀ a ∈ L, |avg (L.filter fun x => key x = key a) f| ≤ ε)
    (hm : ∀ x ∈ L, ∀ y ∈ L, key x = key y → Move R H z x y) :
    pairing L f R z ≤ ε*(1+energy L f) + 6*edge R H*energy L f := by
  rw [pairing_eq]
  apply (within_classes key hl he (fun x _ => major R f z x)
    (fun x hx y hy hh => (hm x hx y hy hh).product hs f)).trans
  rw [avg.add,avg.mul,avg.mul,avg.add,avg.const hl]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right (h.local_bound R z) 1) hp)
    (by linarith only [h.edge_loss R H z])

lemma at_ten (hh : energy L f ≤ 10) (he : 0 ≤ ε) (hs : edge R H ≤ ε)
    (ha : pairing L f R z ≤ ε*(1+energy L f) + 6*edge R H*energy L f) :
    pairing L f R z ≤ 71*ε := by
  linarith only [ha,mul_le_mul_of_nonneg_left hh he,
    mul_le_mul_of_nonneg_right hs (energy_nn L f)]

end DF.Paths
end FourTerm
