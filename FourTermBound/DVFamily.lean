module

public import FourTermBound.DVCons

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {S b t r : ℕ}

structure Family (W : Inverse D) (q m : ℕ) where
  V : Fin m → Pt D.m
  Y : Fin m → Pt D.m
  plane : Plane W q V
  off : Off D q V Y

namespace Family

def rows (F : Family W q m) (i : Fin m) := head a (cross D F.V F.Y i)

def empty (W : Inverse D) (q : ℕ) : Family W q 0 where
  V := Fin.elim0
  Y := Fin.elim0
  plane := ⟨fun i => Fin.elim0 i,fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  off := fun _ i => Fin.elim0 i

def detects (F : Family W q m) (p t : ℕ) :=
  ∀ y, ¬ Matches p y 0 → t ≤ (visible p F.rows y).card

end Family

def Extend (W : Inverse D) (p e S : ℕ) :=
  ∀ m, m < S → ∀ (F : Family W (p^e) m) (b : Pt a), ¬ Matches p b 0 →
    ∃ (G : Family W (p^e) (m+1)) (x : Pt a), G.rows = cons x F.rows ∧ ¬ (p:ℤ) ∣ pairing x b

theorem Extend.partialBlock (hp : p.Prime) (h : Extend W p e S)
    {F : Family W (p^e) m} (ht : F.detects p t)
    (hb : b ≤ a) (hm : m+b ≤ S) :
    ∃ (G : Family W (p^e) (m+b)) (L : Fin b → Pt a),
      Onto L p ∧ ∀ y, ¬ Matches p y 0 →
        (visible p L y).card + t ≤ (visible p G.rows y).card := by
  induction b with
  | zero =>
    refine ⟨F,Fin.elim0,fun _ => ⟨0,fun i => Fin.elim0 i⟩,fun y hy => ?_⟩
    simpa [visible] using ht y hy
  | succ b ih =>
    obtain ⟨G,L,hL,hd⟩ := ih (by omega) (by omega)
    obtain ⟨z,hz,hz'⟩ := annihilator hp hb L
    obtain ⟨G',x,hx,hn⟩ := h _ (by omega : m+b < S) G z hz
    refine ⟨G',cons x L,onto_cons hp hL hz' hn,fun y hy => ?_⟩
    rw [hx,visible_cons,visible_cons,add_assoc]
    exact Nat.add_le_add_left (hd y hy) _

theorem Extend.blocks (hp : p.Prime) (h : Extend W p e S) (ht : t*a ≤ S) :
    ∃ F : Family W (p^e) (t*a), F.detects p t := by
  induction t with
  | zero =>
    rw [zero_mul]
    exact ⟨Family.empty _ _,fun _ _ => Nat.zero_le _⟩
  | succ t ih =>
    rw [Nat.succ_mul] at ht ⊢
    obtain ⟨F,hF⟩ := ih (by omega)
    obtain ⟨G,L,hL,hd⟩ := h.partialBlock hp hF le_rfl ht
    refine ⟨G,fun y hy => ?_⟩
    have hn := visible_pos hp hL hy
    exact le_trans (by omega) (hd y hy)

theorem Extend.linearize (hp : p.Prime) (h : Extend W p e (Sstar a r)) :
    Linearization W p e r := by
  have he : r * Dprime r * a = Sstar a r := by unfold Sstar; ring
  have hh := h.blocks hp he.le
  rw [he] at hh
  obtain ⟨F,hF⟩ := hh
  exact ⟨F.plane.directions,cross D F.V F.Y,⟨F.plane.diagonal F.off _⟩,hF⟩

end CY
end FourTerm
