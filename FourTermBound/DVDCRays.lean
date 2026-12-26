module

public import FourTermBound.DVDCCyclic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open DG DI.Sample
variable {I J : Box} {N q : ℕ} {c t ε : ℝ} {f : Pt J.n → ℝ}

variable {x y z : Residue J} {a b : ℕ} {μ : Residue J → ℝ}

def ray (J : Box) (a : ℕ) : Form (Residue J) :=
  AddMonoidHom.fst _ _ + a • AddMonoidHom.snd _ _

lemma ray_at (J : Box) (a : ℕ) (x : Residue J × Residue J) :
    ray J a x = x.1 + a • x.2 := rfl

lemma ray_add (J : Box) (a b : ℕ) (x : Residue J × Residue J) :
    ray J (a+b) x = ray J a x + b • x.2 := by
  rw [ray_at,ray_at,add_smul,add_assoc]

lemma cancel (hj : Sides J N) (ha : a ∣ 6) (he : a • x = a • y) : x = y := by
  funext i
  have hu := (ZMod.isUnit_iff_coprime a (J.H i)).mpr ((hj.six i).of_dvd_right ha).symm
  have hi := congrFun he i
  simp only [Pi.smul_apply,nsmul_eq_mul] at hi
  exact hu.mul_left_cancel hi

lemma ray_free (hj : Sides J N) (hu : a ≤ b) (hd : b-a ∣ 6) :
    Free (ray J a) (ray J b) := by
  intro x y he
  have h₁ : ray J a x = ray J a y := congrArg Prod.fst he
  have h₂ : ray J b x = ray J b y := congrArg Prod.snd he
  have hh : ray J a x + (b-a) • x.2 = ray J a y + (b-a) • y.2 := by
    rw [← ray_add,← ray_add,Nat.add_sub_of_le hu,h₂]
  rw [h₁] at hh
  have hy := cancel hj hd (add_left_cancel hh)
  rw [ray_at,ray_at,hy] at h₁
  exact Prod.ext (add_right_cancel h₁) hy

theorem independent (hj : Sides J N) :
    Quad (ray J 0) (ray J 1) (ray J 2) (ray J 3) := by
  constructor <;> exact ray_free hj (by decide) (by decide)

lemma ray_project (x d : Pt J.n) (i : ℕ) :
    ray J i (project J x, project J d) = project J (x + i • d) := by
  rw [ray_at,map_add,map_nsmul]

end DC
end FourTerm
