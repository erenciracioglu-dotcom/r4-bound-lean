module

public import FourTermBound.DVSiteCoefficients

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


variable {j : Fin J.n} {X : Line n f}


open Signal.Selection Smoothing
variable {V : Fin n → ℕ} {M : DK.Frame f}

/-- Zero out the rows which do not give equations of U. -/
def masked (M : DK.Frame f) (X : Line n f) (i : Fin f) (l : Fin n) :=
  if i ∈ M.free then 0 else matrixLine M X (axis l) i

structure Table (M : DK.Frame f) (X : Line n f) (V : Fin n → ℕ) (N : ℕ) (L : ℝ) where
  q : Fin f → Fin n → ℕ
  z : Fin f → Pt n
  pos : ∀ i l, 0 < q i l
  short : ∀ i l, (q i l:ℝ) ≤ exp (7*L)
  near : ∀ i l, (V l:ℝ)*N*|masked M X i l-z i l/q i l| ≤ exp (20*L)

lemma Approximates.obtain_table (hL : 0 ≤ L) (h : Approximates M X V N L) :
    Nonempty (Table M X V N L) := by
  have he (i : Fin f) (l : Fin n) :
      ∃ q : ℕ, ∃ z : ℤ, 0 < q ∧ (q:ℝ) ≤ exp (7*L) ∧
        (V l:ℝ)*N*|masked M X i l-z/q| ≤ exp (20*L) := by
    by_cases hi : i ∈ M.free
    · exact ⟨1,0,Nat.zero_lt_one,by rw [Nat.cast_one]; exact one_le_exp (by positivity),
        by simp [masked,hi]; positivity⟩
    obtain ⟨q,hq,hs,z,hz⟩ := h i hi l
    exact ⟨q,z,hq,hs,by simpa only [masked,ite_eq_right hi] using hz⟩
  choose q z hp hq hz using he
  exact ⟨⟨q,z,hp,hq,hz⟩⟩

def realLine (R : Fin f → Vec n) : Line n f where
  toFun x i := ∑ l, R i l * x l
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]

lemma realLine_axis (R : Fin f → Vec n) (i : Fin f) (l : Fin n) :
    realLine R (axis l) i = R i l := by
  simp [realLine,axis,Pi.single_apply]

lemma matrix_value (M : DK.Frame f) (X : Line n f) (x : Pt n) (i : Fin f)
    (hi : i ∉ M.free) :
    realLine (masked M X) x i = matrixLine M X x i := by
  have h := linear_zero (realLine (masked M X) - matrixLine M X) i
    (fun j => by rw [AddMonoidHom.sub_apply,Pi.sub_apply,realLine_axis,
      masked,ite_eq_right hi,sub_self]) x
  exact sub_eq_zero.mp h

end DH
end FourTerm
