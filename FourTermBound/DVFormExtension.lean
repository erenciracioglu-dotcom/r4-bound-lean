module

public import FourTermBound.DVDHExterior
public import FourTermBound.DVRealCoefficients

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

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

def extension (Q : Quad n) : Form n where
  c := Q.c
  l := Q.l
  H i j := Q.q i j + Q.q j i
  symm _ _ := add_comm _ _

lemma extension_at (Q : Quad n) (x : Pt n) :
    (extension Q).eval (asReal x) = Q.eval x := by
  have hs : (∑ i, ∑ j, Q.q j i * x j * x i) = ∑ i, ∑ j, Q.q i j * x i * x j :=
    sum_comm
  have he : (∑ i, ∑ j, Q.q i j * x j * x i) = ∑ i, ∑ j, Q.q i j * x i * x j :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp only [extension,Form.eval,asReal,Quad.eval,sum_add_distrib,add_mul,sum_mul,div_eq_mul_inv]
  have twice (f : Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, f i j * (2:ℝ)⁻¹) = (∑ i, ∑ j, f i j) * (2:ℝ)⁻¹ := by
    simp only [sum_mul]
  rw [twice (fun i j => Q.q i j * x j * x i),twice (fun i j => Q.q j i * x j * x i)]
  linarith only [hs,he]

lemma affine_extension {f : Pt n → ℝ} (h : Affine f) :
    ∃ Q : Form n, Q.H = 0 ∧ ∀ x, Q.eval (asReal x) = f x := by
  obtain ⟨c,l,rfl⟩ := h
  exact ⟨⟨c,l,0,fun _ _ => rfl⟩,rfl,by simp [Form.eval,form,asReal]⟩

lemma to_factor (g : Orbit n d k) :
    ∃ E : DS.Factor n d k, ∀ x, E.eval (asReal x) = pointAt g x := by
  choose X hx he using fun j => affine_extension (g.aff j)
  choose Z hz using g.quad
  exact ⟨⟨X,fun i => extension (Z i),hx⟩,fun y =>
    Prod.ext (funext fun i => he i y) (funext fun j => (extension_at _ _).trans (hz j y))⟩

def embed {f : Pt n → Vec t} (T : Vec t →ₗ[ℝ] Signal.Pair d k) (h : Phase.Coordinates f) :
    Orbit n d k where
  X y := (T (f y)).1
  Z y := (T (f y)).2
  aff := (h.map_pair T).1
  quad j := ((h.map_pair T).2 j).quadratic

lemma prod_at (G : Law d k) (g g' : Orbit n d k) (x : Pt n) :
    pointAt (product G g g') x = G.prod (pointAt g x) (pointAt g' x) := rfl

end DH
end FourTerm
