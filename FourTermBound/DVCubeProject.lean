module

public import FourTermBound.DVCubeDual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
namespace Cube
open Grid
variable {κ ι : Type} [Fintype κ] {d : ℕ} {W : Kernel d} {R : κ → κ → Pt d}
  {Z : Space W κ} {v : Option ι → κ → ℤ}
variable [DecidableEq κ] [Fintype ι] {η : Option ι → κ → ℤ} {D : ℤ}

lemma project {c : κ → ℤ} {s : κ} {z : Vec d}
    (h : test R (error v η D s) c z = 0) :
    (D:ℝ) * test R (unitAt s) c z = ∑ i, (v i s:ℝ) * test R (η i) c z := by
  change onLeft R c z (error v η D s) = 0 at h
  simp only [error,map_sub,map_sum,map_zsmul] at h
  simp only [zsmul_eq_mul,sub_eq_zero] at h
  exact h

def Silent (W : Kernel d) (R : κ → κ → Pt d) (v η : Option ι → κ → ℤ) (D : ℤ) :=
  ∀ s t z, W.mem z → test R (error v η D s) (unitAt t) z = 0

lemma Silent.any (h : Silent W R v η D) (s : κ) (c : κ → ℤ) (z : Vec d) (hz : W.mem z) :
    test R (error v η D s) c z = 0 := by
  have eq : c = ∑ t, c t • unitAt t := by
    funext t
    simp [zsmul_eq_mul,unitAt,mul_ite]
  have ht (t : κ) : onLeft R (error v η D s) z (unitAt t) = 0 :=
    (test_symm R _ _ z).trans (h s t z hz)
  rw [test_symm]
  change onLeft R (error v η D s) z c = 0
  rw [eq,map_sum]
  simp only [map_zsmul,ht,smul_zero,sum_const_zero]

lemma Silent.both (h : Silent W R v η D) (s t : κ) (z : Vec d) (hz : W.mem z) :
    (D:ℝ)^2 * test R (unitAt s) (unitAt t) z =
      ∑ i, ∑ j, (v i s:ℝ) * v j t * test R (η i) (η j) z := by
  rw [sq,mul_assoc,project (h s t z hz),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm,test_symm R (η i),project (h.any t _ z hz),mul_sum]
  exact sum_congr rfl fun j _ => by rw [test_symm R (η j),mul_assoc]

lemma exchange {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    ∑ s, ∑ t, ∑ i, ∑ j, f s t i j = ∑ i, ∑ j, ∑ s, ∑ t, f s t i j := by
  calc
    _ = ∑ s, ∑ i, ∑ t, ∑ j, f s t i j := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ s, ∑ t, ∑ j, f s t i j := sum_comm
    _ = ∑ i, ∑ s, ∑ j, ∑ t, f s t i j :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

lemma Silent.expand (h : Silent W R v η D) (Z : Space W κ) :
    (D:ℝ)^2 * (2 * pair R Z.val) = ∑ i, ∑ j, test R (η i) (η j) (cross Z (v i) (v j)) := by
  have eq (s t : κ) := h.both s t _ (inside Z s t)
  simp only [test,unit_contract] at eq
  rw [← pair_symm R (symmetric Z)]
  simp only [mul_sum,eq,test_cross]
  exact exchange (fun s t i j => (v i s:ℝ) * v j t * test R (η i) (η j) (Z.val s t))

end Cube
end DM
end FourTerm
