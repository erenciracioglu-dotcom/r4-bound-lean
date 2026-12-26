module

public import FourTermBound.DVDCCut
public import FourTermBound.DVGroup

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DC
variable {G : Type} [AddCommGroup G] [Fintype G] {q : ℕ} {c ε : ℝ}
  {a b f g : G → ℝ} {d : Bool} {T : G × G ≃+ G × G}

variable {h : G} {R η v p : ℝ}

variable {H L : ℝ} {X Y W : G → ℝ}

open Grid
variable {m : ℕ} {K : ℝ} {T' : G → ℝ}

def ByInt (x y : Vec m) : Prop := ∃ b : Pt m, x = y + asReal b

def Period (φ : Vec m → ℝ) : Prop := ∀ x b, φ (x + asReal b) = φ x

structure LogControl (K : ℝ) (φ : Vec m → ℝ) : Prop where
  nonneg : 0 ≤ K
  pos : ∀ x, 0 < φ x
  cap : ∀ x, φ x ≤ 1
  period : Period φ
  lip : ∀ x y r, 0 ≤ r → Bounded (x-y) r → |log (φ x) - log (φ y)| ≤ K*r

/-- Linear torus tests at exactly the dimension and logarithmic
Lipschitz budget in DB (3). An arbitrary initial point is allowed. -/
def Torus (p : ℝ) (T : G → ℝ) : Prop :=
  ∃ (m : ℕ) (K : ℝ) (φ : Vec m → ℝ) (Γ : G → Vec m),
    (m:ℝ)*log (2+p+m+K) ≤ p ∧ LogControl K φ ∧
    (∀ x y z, ByInt (Γ (x+y) - Γ x) (Γ (z+y) - Γ z)) ∧
    T = fun x => φ (Γ x)

omit [Fintype G] in
lemma Torus.translate (ht : Torus p T') (h : G) : Torus p (fun x => T' (x+h)) := by
  obtain ⟨m,K,φ,Γ,hk,hφ,hΓ,rfl⟩ := ht
  refine ⟨m,K,φ,fun x => Γ (x+h),hk,hφ,?_,rfl⟩
  intro x y z
  simpa only [add_right_comm x h y,add_right_comm z h y] using hΓ (x+h) y (z+h)

omit [Fintype G] in
lemma Torus.cap (ht : Torus p T') : Capped T' 1 := by
  obtain ⟨_,_,φ,Γ,_,hφ,_,rfl⟩ := ht
  exact ⟨fun x => (hφ.pos _).le,fun x => hφ.cap _⟩

lemma LogControl.loss {φ : Vec m → ℝ} (hφ : LogControl K φ)
    (x y : Vec m) (r : ℝ) (hr : 0 ≤ r) (hx : Bounded (x-y) r) :
    |φ x - φ y| ≤ K*r := by
  have aux (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s ≤ 1)
      (hh : log s - log t ≤ K*r) : s - t ≤ K*r := by
    have hv := log_le_sub_one_of_pos (div_pos ht hs)
    rw [log_div ht.ne' hs.ne'] at hv
    have ha : 1-K*r ≤ t/s := by linarith only [hh,hv]
    have hn := mul_le_mul_of_nonneg_left hs' (mul_nonneg hφ.nonneg hr)
    linarith only [(le_div_iff₀ hs).mp ha,hn]
  have hl := abs_le.mp (hφ.lip x y r hr hx)
  exact abs_sub_le_iff.mpr ⟨aux _ _ (hφ.pos _) (hφ.pos _) (hφ.cap _) hl.2,
    aux _ _ (hφ.pos _) (hφ.pos _) (hφ.cap _) (by linarith only [hl.1])⟩

end DC
end FourTerm
