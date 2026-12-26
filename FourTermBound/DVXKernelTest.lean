module

public import FourTermBound.DVDCTorusTest
public import FourTermBound.DVCZKernel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
open Grid
variable {G : Type} [AddCommGroup G] {n m : ℕ}
variable {Γ : G → Vec m} {φ : Vec m → ℝ} {p K : ℝ}

/-- Astra's `Torus.encode` with the number of horizontal coordinates kept:
the test has exactly the `m` coordinates of the torus map. -/
theorem encode_rank (hb : (m:ℝ)*log (2+p+m+K) ≤ p) (h : LogControl K φ)
    (hΓ : ∀ x y z, ByInt (Γ (x+y) - Γ x) (Γ (z+y) - Γ z)) (hp : 10 ≤ p)
    (P : Pt n →+ G) :
    ∃ (F : Test m 0) (g : Orbit n m 0), Data F (2*p) ∧
      ∀ x, g.test F x = φ (Γ (P x)) := by
  obtain ⟨X,hX,hp'⟩ := phase_lift hΓ P
  refine ⟨h.test,⟨X,0,hX,fun j => Fin.elim0 j⟩,h.data hp hb,fun x => ?_⟩
  change φ (X x) = φ (Γ (P x))
  obtain ⟨b,hb⟩ := hp' x
  rw [hb,h.period]

end DC

namespace CZ
open ShiftRoth Grid
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}
variable {Γ : Finset (CharG G)} {K p : ℝ}

/-- A translate of the kernel of a set of characters as a test with
exactly `card Γ` horizontal coordinates. -/
theorem kernel_test (hk : 0 ≤ K) (w : ℝ) (hp : size Γ*log (2+p+size Γ+8*K) ≤ p)
    (hp10 : 10 ≤ p) (z : G) (P : Pt n →+ G) :
    ∃ (F : Test Γ.card 0) (g : Orbit n Γ.card 0), Data F (2*p) ∧
      ∀ x, g.test F x = kernel Γ K w (P x + z) := by
  obtain ⟨F,g,hd,hv⟩ := DC.encode_rank (Γ := fun x => data Γ (x+z))
    (φ := fun y : Vec Γ.card => flat K w (radius y)) hp (flat_control hk w)
    (fun x y u => by
      simpa only [add_right_comm x z y,add_right_comm u z y] using
        constant_step Γ (x+z) y (u+z)) hp10 P
  refine ⟨F,g,hd,fun x => ?_⟩
  rw [hv]
  simp only [kernel,radius_data]

end CZ
end FourTerm
