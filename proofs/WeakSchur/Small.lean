import WeakSchur.Tiny

/-! Complete decision trees on the two small intervals. Each branch is
a binary colour choice. Forced assignments and contradictions give all
summands explicitly. The surviving leaves specify every colour. -/
namespace WeakSchur.Tiny
set_option maxHeartbeats 7000000

theorem pattern3 (c : Colouring) (av : Avoid c 3 23) :
    ∃ d, Matches 23 c word3 d := by
  let d := c 1
  have h1 : c 1 = d := rfl
  refine ⟨d,?_⟩
  apply splitAt (c 2) d
  · intro h2
    apply splitAt (c 3) d
    · intro h3
      have h6 : c 6 = !d := push0 (fun h6 => bad3 av 1 2 3 6 (by decide) h1 h2 h3 h6)
      apply splitAt (c 4) d
      · intro h4
        have h7 : c 7 = !d := push0 (fun h7 => bad3 av 1 2 4 7 (by decide) h1 h2 h4 h7)
        have h8 : c 8 = !d := push0 (fun h8 => bad3 av 1 3 4 8 (by decide) h1 h3 h4 h8)
        have h9 : c 9 = !d := push0 (fun h9 => bad3 av 2 3 4 9 (by decide) h2 h3 h4 h9)
        have h21 : c 21 = d := push1 (fun h21 => bad3 av 6 7 8 21 (by decide) h6 h7 h8 h21)
        have h22 : c 22 = d := push1 (fun h22 => bad3 av 6 7 9 22 (by decide) h6 h7 h9 h22)
        have h23 : c 23 = d := push1 (fun h23 => bad3 av 6 8 9 23 (by decide) h6 h8 h9 h23)
        have h18 : c 18 = !d := push0 (fun h18 => bad3 av 1 2 18 21 (by decide) h1 h2 h18 h21)
        have h19 : c 19 = !d := push0 (fun h19 => bad3 av 1 2 19 22 (by decide) h1 h2 h19 h22)
        have h20 : c 20 = !d := push0 (fun h20 => bad3 av 1 2 20 23 (by decide) h1 h2 h20 h23)
        have h17 : c 17 = !d := push0 (fun h17 => bad3 av 1 3 17 21 (by decide) h1 h3 h17 h21)
        have h16 : c 16 = !d := push0 (fun h16 => bad3 av 1 4 16 21 (by decide) h1 h4 h16 h21)
        have h15 : c 15 = !d := push0 (fun h15 => bad3 av 2 4 15 21 (by decide) h2 h4 h15 h21)
        have h14 : c 14 = !d := push0 (fun h14 => bad3 av 3 4 14 21 (by decide) h3 h4 h14 h21)
        have h5 : c 5 = d := push1 (fun h5 => bad3 av 5 6 7 18 (by decide) h5 h6 h7 h18)
        have h10 : c 10 = !d := push0 (fun h10 => bad3 av 1 4 5 10 (by decide) h1 h4 h5 h10)
        have h11 : c 11 = !d := push0 (fun h11 => bad3 av 2 4 5 11 (by decide) h2 h4 h5 h11)
        have h12 : c 12 = !d := push0 (fun h12 => bad3 av 3 4 5 12 (by decide) h3 h4 h5 h12)
        have h13 : c 13 = !d := push0 (fun h13 => bad3 av 3 5 13 21 (by decide) h3 h5 h13 h21)
        intro i lo hi
        interval_cases i <;> assumption
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          have h8 : c 8 = !d := push0 (fun h8 => bad3 av 1 2 5 8 (by decide) h1 h2 h5 h8)
          have h9 : c 9 = !d := push0 (fun h9 => bad3 av 1 3 5 9 (by decide) h1 h3 h5 h9)
          have h18 : c 18 = d := push1 (fun h18 => bad3 av 4 6 8 18 (by decide) h4 h6 h8 h18)
          have h21 : c 21 = d := push1 (fun h21 => bad3 av 4 8 9 21 (by decide) h4 h8 h9 h21)
          exact (bad3 av 1 2 18 21 (by decide) h1 h2 h18 h21).elim
        · intro h5
          have h15 : c 15 = d := push1 (fun h15 => bad3 av 4 5 6 15 (by decide) h4 h5 h6 h15)
          have h19 : c 19 = !d := push0 (fun h19 => bad3 av 1 3 15 19 (by decide) h1 h3 h15 h19)
          have h10 : c 10 = !d := push0 (fun h10 => bad3 av 2 3 10 15 (by decide) h2 h3 h10 h15)
          exact (bad3 av 4 5 10 19 (by decide) h4 h5 h10 h19).elim
    · intro h3
      apply splitAt (c 4) d
      · intro h4
        have h7 : c 7 = !d := push0 (fun h7 => bad3 av 1 2 4 7 (by decide) h1 h2 h4 h7)
        apply splitAt (c 5) d
        · intro h5
          have h8 : c 8 = !d := push0 (fun h8 => bad3 av 1 2 5 8 (by decide) h1 h2 h5 h8)
          have h11 : c 11 = !d := push0 (fun h11 => bad3 av 2 4 5 11 (by decide) h2 h4 h5 h11)
          have h18 : c 18 = d := push1 (fun h18 => bad3 av 3 7 8 18 (by decide) h3 h7 h8 h18)
          have h21 : c 21 = d := push1 (fun h21 => bad3 av 3 7 11 21 (by decide) h3 h7 h11 h21)
          exact (bad3 av 1 2 18 21 (by decide) h1 h2 h18 h21).elim
        · intro h5
          have h15 : c 15 = d := push1 (fun h15 => bad3 av 3 5 7 15 (by decide) h3 h5 h7 h15)
          have h18 : c 18 = !d := push0 (fun h18 => bad3 av 1 2 15 18 (by decide) h1 h2 h15 h18)
          have h10 : c 10 = !d := push0 (fun h10 => bad3 av 1 4 10 15 (by decide) h1 h4 h10 h15)
          exact (bad3 av 3 5 10 18 (by decide) h3 h5 h10 h18).elim
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          have h8 : c 8 = !d := push0 (fun h8 => bad3 av 1 2 5 8 (by decide) h1 h2 h5 h8)
          have h15 : c 15 = d := push1 (fun h15 => bad3 av 3 4 8 15 (by decide) h3 h4 h8 h15)
          have h9 : c 9 = !d := push0 (fun h9 => bad3 av 1 5 9 15 (by decide) h1 h5 h9 h15)
          have h21 : c 21 = !d := push0 (fun h21 => bad3 av 1 5 15 21 (by decide) h1 h5 h15 h21)
          exact (bad3 av 4 8 9 21 (by decide) h4 h8 h9 h21).elim
        · intro h5
          have h12 : c 12 = d := push1 (fun h12 => bad3 av 3 4 5 12 (by decide) h3 h4 h5 h12)
          have h9 : c 9 = !d := push0 (fun h9 => bad3 av 1 2 9 12 (by decide) h1 h2 h9 h12)
          have h15 : c 15 = !d := push0 (fun h15 => bad3 av 1 2 12 15 (by decide) h1 h2 h12 h15)
          have h16 : c 16 = d := push1 (fun h16 => bad3 av 3 4 9 16 (by decide) h3 h4 h9 h16)
          have h23 : c 23 = d := push1 (fun h23 => bad3 av 3 5 15 23 (by decide) h3 h5 h15 h23)
          have h6 : c 6 = d := push1 (fun h6 => bad3 av 4 5 6 15 (by decide) h4 h5 h6 h15)
          exact (bad3 av 1 6 16 23 (by decide) h1 h6 h16 h23).elim
  · intro h2
    apply splitAt (c 3) d
    · intro h3
      apply splitAt (c 4) d
      · intro h4
        have h8 : c 8 = !d := push0 (fun h8 => bad3 av 1 3 4 8 (by decide) h1 h3 h4 h8)
        apply splitAt (c 5) d
        · intro h5
          have h9 : c 9 = !d := push0 (fun h9 => bad3 av 1 3 5 9 (by decide) h1 h3 h5 h9)
          have h12 : c 12 = !d := push0 (fun h12 => bad3 av 3 4 5 12 (by decide) h3 h4 h5 h12)
          have h19 : c 19 = d := push1 (fun h19 => bad3 av 2 8 9 19 (by decide) h2 h8 h9 h19)
          have h23 : c 23 = d := push1 (fun h23 => bad3 av 2 9 12 23 (by decide) h2 h9 h12 h23)
          exact (bad3 av 1 3 19 23 (by decide) h1 h3 h19 h23).elim
        · intro h5
          have h15 : c 15 = d := push1 (fun h15 => bad3 av 2 5 8 15 (by decide) h2 h5 h8 h15)
          have h10 : c 10 = !d := push0 (fun h10 => bad3 av 1 4 10 15 (by decide) h1 h4 h10 h15)
          have h20 : c 20 = !d := push0 (fun h20 => bad3 av 1 4 15 20 (by decide) h1 h4 h15 h20)
          exact (bad3 av 2 8 10 20 (by decide) h2 h8 h10 h20).elim
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          have h9 : c 9 = !d := push0 (fun h9 => bad3 av 1 3 5 9 (by decide) h1 h3 h5 h9)
          have h15 : c 15 = d := push1 (fun h15 => bad3 av 2 4 9 15 (by decide) h2 h4 h9 h15)
          have h11 : c 11 = !d := push0 (fun h11 => bad3 av 1 3 11 15 (by decide) h1 h3 h11 h15)
          have h19 : c 19 = !d := push0 (fun h19 => bad3 av 1 3 15 19 (by decide) h1 h3 h15 h19)
          have h7 : c 7 = !d := push0 (fun h7 => bad3 av 3 5 7 15 (by decide) h3 h5 h7 h15)
          have h6 : c 6 = d := push1 (fun h6 => bad3 av 2 6 11 19 (by decide) h2 h6 h11 h19)
          have h10 : c 10 = d := push1 (fun h10 => bad3 av 2 7 10 19 (by decide) h2 h7 h10 h19)
          exact (bad3 av 1 3 6 10 (by decide) h1 h3 h6 h10).elim
        · intro h5
          have h11 : c 11 = d := push1 (fun h11 => bad3 av 2 4 5 11 (by decide) h2 h4 h5 h11)
          have h7 : c 7 = !d := push0 (fun h7 => bad3 av 1 3 7 11 (by decide) h1 h3 h7 h11)
          have h15 : c 15 = !d := push0 (fun h15 => bad3 av 1 3 11 15 (by decide) h1 h3 h11 h15)
          have h13 : c 13 = d := push1 (fun h13 => bad3 av 2 4 7 13 (by decide) h2 h4 h7 h13)
          have h9 : c 9 = d := push1 (fun h9 => bad3 av 2 4 9 15 (by decide) h2 h4 h9 h15)
          exact (bad3 av 1 3 9 13 (by decide) h1 h3 h9 h13).elim
    · intro h3
      apply splitAt (c 4) d
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          have h10 : c 10 = !d := push0 (fun h10 => bad3 av 1 4 5 10 (by decide) h1 h4 h5 h10)
          have h15 : c 15 = d := push1 (fun h15 => bad3 av 2 3 10 15 (by decide) h2 h3 h10 h15)
          have h9 : c 9 = !d := push0 (fun h9 => bad3 av 1 5 9 15 (by decide) h1 h5 h9 h15)
          have h21 : c 21 = !d := push0 (fun h21 => bad3 av 1 5 15 21 (by decide) h1 h5 h15 h21)
          exact (bad3 av 2 9 10 21 (by decide) h2 h9 h10 h21).elim
        · intro h5
          have h10 : c 10 = d := push1 (fun h10 => bad3 av 2 3 5 10 (by decide) h2 h3 h5 h10)
          have h15 : c 15 = !d := push0 (fun h15 => bad3 av 1 4 10 15 (by decide) h1 h4 h10 h15)
          have h8 : c 8 = d := push1 (fun h8 => bad3 av 2 5 8 15 (by decide) h2 h5 h8 h15)
          have h22 : c 22 = d := push1 (fun h22 => bad3 av 2 5 15 22 (by decide) h2 h5 h15 h22)
          exact (bad3 av 4 8 10 22 (by decide) h4 h8 h10 h22).elim
      · intro h4
        have h9 : c 9 = d := push1 (fun h9 => bad3 av 2 3 4 9 (by decide) h2 h3 h4 h9)
        apply splitAt (c 5) d
        · intro h5
          have h15 : c 15 = !d := push0 (fun h15 => bad3 av 1 5 9 15 (by decide) h1 h5 h9 h15)
          have h10 : c 10 = d := push1 (fun h10 => bad3 av 2 3 10 15 (by decide) h2 h3 h10 h15)
          have h20 : c 20 = d := push1 (fun h20 => bad3 av 2 3 15 20 (by decide) h2 h3 h15 h20)
          exact (bad3 av 1 9 10 20 (by decide) h1 h9 h10 h20).elim
        · intro h5
          have h10 : c 10 = d := push1 (fun h10 => bad3 av 2 3 5 10 (by decide) h2 h3 h5 h10)
          have h12 : c 12 = d := push1 (fun h12 => bad3 av 3 4 5 12 (by decide) h3 h4 h5 h12)
          have h20 : c 20 = !d := push0 (fun h20 => bad3 av 1 9 10 20 (by decide) h1 h9 h10 h20)
          have h22 : c 22 = !d := push0 (fun h22 => bad3 av 1 9 12 22 (by decide) h1 h9 h12 h22)
          have h23 : c 23 = !d := push0 (fun h23 => bad3 av 1 10 12 23 (by decide) h1 h10 h12 h23)
          have h17 : c 17 = d := push1 (fun h17 => bad3 av 2 3 17 22 (by decide) h2 h3 h17 h22)
          have h18 : c 18 = d := push1 (fun h18 => bad3 av 2 3 18 23 (by decide) h2 h3 h18 h23)
          have h7 : c 7 = !d := push0 (fun h7 => bad3 av 1 7 9 17 (by decide) h1 h7 h9 h17)
          have h8 : c 8 = !d := push0 (fun h8 => bad3 av 1 8 9 18 (by decide) h1 h8 h9 h18)
          exact (bad3 av 5 7 8 20 (by decide) h5 h7 h8 h20).elim

theorem pattern4 (c : Colouring) (av : Avoid c 4 51) :
    ∃ d, Matches 51 c word4A d ∨ Matches 51 c word4B d ∨ Matches 51 c word4C d := by
  let d := c 1
  have h1 : c 1 = d := rfl
  refine ⟨d,?_⟩
  apply splitAt (c 2) d
  · intro h2
    apply splitAt (c 3) d
    · intro h3
      apply splitAt (c 4) d
      · intro h4
        have h10 : c 10 = !d := push0 (fun h10 => bad4 av 1 2 3 4 10 (by decide) h1 h2 h3 h4 h10)
        apply splitAt (c 5) d
        · intro h5
          have h11 : c 11 = !d := push0 (fun h11 => bad4 av 1 2 3 5 11 (by decide) h1 h2 h3 h5 h11)
          have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 2 4 5 12 (by decide) h1 h2 h4 h5 h12)
          have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 3 4 5 13 (by decide) h1 h3 h4 h5 h13)
          have h14 : c 14 = !d := push0 (fun h14 => bad4 av 2 3 4 5 14 (by decide) h2 h3 h4 h5 h14)
          have h46 : c 46 = d := push1 (fun h46 => bad4 av 10 11 12 13 46 (by decide) h10 h11 h12 h13 h46)
          have h47 : c 47 = d := push1 (fun h47 => bad4 av 10 11 12 14 47 (by decide) h10 h11 h12 h14 h47)
          have h48 : c 48 = d := push1 (fun h48 => bad4 av 10 11 13 14 48 (by decide) h10 h11 h13 h14 h48)
          have h49 : c 49 = d := push1 (fun h49 => bad4 av 10 12 13 14 49 (by decide) h10 h12 h13 h14 h49)
          have h50 : c 50 = d := push1 (fun h50 => bad4 av 11 12 13 14 50 (by decide) h11 h12 h13 h14 h50)
          have h40 : c 40 = !d := push0 (fun h40 => bad4 av 1 2 3 40 46 (by decide) h1 h2 h3 h40 h46)
          have h41 : c 41 = !d := push0 (fun h41 => bad4 av 1 2 3 41 47 (by decide) h1 h2 h3 h41 h47)
          have h42 : c 42 = !d := push0 (fun h42 => bad4 av 1 2 3 42 48 (by decide) h1 h2 h3 h42 h48)
          have h43 : c 43 = !d := push0 (fun h43 => bad4 av 1 2 3 43 49 (by decide) h1 h2 h3 h43 h49)
          have h44 : c 44 = !d := push0 (fun h44 => bad4 av 1 2 3 44 50 (by decide) h1 h2 h3 h44 h50)
          have h39 : c 39 = !d := push0 (fun h39 => bad4 av 1 2 4 39 46 (by decide) h1 h2 h4 h39 h46)
          have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 2 5 38 46 (by decide) h1 h2 h5 h38 h46)
          have h37 : c 37 = !d := push0 (fun h37 => bad4 av 1 3 5 37 46 (by decide) h1 h3 h5 h37 h46)
          have h36 : c 36 = !d := push0 (fun h36 => bad4 av 1 4 5 36 46 (by decide) h1 h4 h5 h36 h46)
          have h35 : c 35 = !d := push0 (fun h35 => bad4 av 2 4 5 35 46 (by decide) h2 h4 h5 h35 h46)
          have h34 : c 34 = !d := push0 (fun h34 => bad4 av 3 4 5 34 46 (by decide) h3 h4 h5 h34 h46)
          have h6 : c 6 = d := push1 (fun h6 => bad4 av 6 10 11 12 39 (by decide) h6 h10 h11 h12 h39)
          have h7 : c 7 = d := push1 (fun h7 => bad4 av 7 10 11 12 40 (by decide) h7 h10 h11 h12 h40)
          have h8 : c 8 = d := push1 (fun h8 => bad4 av 8 10 11 12 41 (by decide) h8 h10 h11 h12 h41)
          have h9 : c 9 = d := push1 (fun h9 => bad4 av 9 10 11 12 42 (by decide) h9 h10 h11 h12 h42)
          have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 2 3 9 15 (by decide) h1 h2 h3 h9 h15)
          have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 2 4 9 16 (by decide) h1 h2 h4 h9 h16)
          have h17 : c 17 = !d := push0 (fun h17 => bad4 av 1 2 5 9 17 (by decide) h1 h2 h5 h9 h17)
          have h18 : c 18 = !d := push0 (fun h18 => bad4 av 1 2 6 9 18 (by decide) h1 h2 h6 h9 h18)
          have h19 : c 19 = !d := push0 (fun h19 => bad4 av 1 2 7 9 19 (by decide) h1 h2 h7 h9 h19)
          have h20 : c 20 = !d := push0 (fun h20 => bad4 av 1 2 8 9 20 (by decide) h1 h2 h8 h9 h20)
          have h21 : c 21 = !d := push0 (fun h21 => bad4 av 1 3 8 9 21 (by decide) h1 h3 h8 h9 h21)
          have h33 : c 33 = !d := push0 (fun h33 => bad4 av 1 3 9 33 46 (by decide) h1 h3 h9 h33 h46)
          have h22 : c 22 = !d := push0 (fun h22 => bad4 av 1 4 8 9 22 (by decide) h1 h4 h8 h9 h22)
          have h32 : c 32 = !d := push0 (fun h32 => bad4 av 1 4 9 32 46 (by decide) h1 h4 h9 h32 h46)
          have h23 : c 23 = !d := push0 (fun h23 => bad4 av 1 5 8 9 23 (by decide) h1 h5 h8 h9 h23)
          have h31 : c 31 = !d := push0 (fun h31 => bad4 av 1 5 9 31 46 (by decide) h1 h5 h9 h31 h46)
          have h24 : c 24 = !d := push0 (fun h24 => bad4 av 1 6 8 9 24 (by decide) h1 h6 h8 h9 h24)
          have h30 : c 30 = !d := push0 (fun h30 => bad4 av 1 6 9 30 46 (by decide) h1 h6 h9 h30 h46)
          have h25 : c 25 = !d := push0 (fun h25 => bad4 av 1 7 8 9 25 (by decide) h1 h7 h8 h9 h25)
          have h29 : c 29 = !d := push0 (fun h29 => bad4 av 1 7 9 29 46 (by decide) h1 h7 h9 h29 h46)
          have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 8 9 28 46 (by decide) h1 h8 h9 h28 h46)
          have h26 : c 26 = !d := push0 (fun h26 => bad4 av 2 7 8 9 26 (by decide) h2 h7 h8 h9 h26)
          have h27 : c 27 = !d := push0 (fun h27 => bad4 av 2 8 9 27 46 (by decide) h2 h8 h9 h27 h46)
          have h51 : c 51 = d := push1 (fun h51 => bad4 av 10 11 12 18 51 (by decide) h10 h11 h12 h18 h51)
          have h45 : c 45 = !d := push0 (fun h45 => bad4 av 1 2 3 45 51 (by decide) h1 h2 h3 h45 h51)
          left; intro i lo hi
          interval_cases i <;> assumption
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 2 3 6 12 (by decide) h1 h2 h3 h6 h12)
            have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 2 4 6 13 (by decide) h1 h2 h4 h6 h13)
            have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 3 4 6 14 (by decide) h1 h3 h4 h6 h14)
            have h15 : c 15 = !d := push0 (fun h15 => bad4 av 2 3 4 6 15 (by decide) h2 h3 h4 h6 h15)
            have h40 : c 40 = d := push1 (fun h40 => bad4 av 5 10 12 13 40 (by decide) h5 h10 h12 h13 h40)
            have h46 : c 46 = d := push1 (fun h46 => bad4 av 5 12 14 15 46 (by decide) h5 h12 h14 h15 h46)
            exact (bad4 av 1 2 3 40 46 (by decide) h1 h2 h3 h40 h46).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 2 3 7 13 (by decide) h1 h2 h3 h7 h13)
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 2 3 4 7 16 (by decide) h2 h3 h4 h7 h16)
              have h34 : c 34 = d := push1 (fun h34 => bad4 av 5 6 10 13 34 (by decide) h5 h6 h10 h13 h34)
              have h40 : c 40 = d := push1 (fun h40 => bad4 av 5 6 13 16 40 (by decide) h5 h6 h13 h16 h40)
              exact (bad4 av 1 2 3 34 40 (by decide) h1 h2 h3 h34 h40).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 5 6 7 10 28 (by decide) h5 h6 h7 h10 h28)
              have h19 : c 19 = !d := push0 (fun h19 => bad4 av 2 3 4 19 28 (by decide) h2 h3 h4 h19 h28)
              have h37 : c 37 = !d := push0 (fun h37 => bad4 av 2 3 4 28 37 (by decide) h2 h3 h4 h28 h37)
              exact (bad4 av 5 6 7 19 37 (by decide) h5 h6 h7 h19 h37).elim
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          have h11 : c 11 = !d := push0 (fun h11 => bad4 av 1 2 3 5 11 (by decide) h1 h2 h3 h5 h11)
          apply splitAt (c 6) d
          · intro h6
            have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 2 3 6 12 (by decide) h1 h2 h3 h6 h12)
            have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 2 5 6 14 (by decide) h1 h2 h5 h6 h14)
            have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 3 5 6 15 (by decide) h1 h3 h5 h6 h15)
            have h16 : c 16 = !d := push0 (fun h16 => bad4 av 2 3 5 6 16 (by decide) h2 h3 h5 h6 h16)
            have h41 : c 41 = d := push1 (fun h41 => bad4 av 4 11 12 14 41 (by decide) h4 h11 h12 h14 h41)
            have h47 : c 47 = d := push1 (fun h47 => bad4 av 4 12 15 16 47 (by decide) h4 h12 h15 h16 h47)
            exact (bad4 av 1 2 3 41 47 (by decide) h1 h2 h3 h41 h47).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 2 3 7 13 (by decide) h1 h2 h3 h7 h13)
              have h17 : c 17 = !d := push0 (fun h17 => bad4 av 2 3 5 7 17 (by decide) h2 h3 h5 h7 h17)
              have h34 : c 34 = d := push1 (fun h34 => bad4 av 4 6 11 13 34 (by decide) h4 h6 h11 h13 h34)
              have h40 : c 40 = d := push1 (fun h40 => bad4 av 4 6 13 17 40 (by decide) h4 h6 h13 h17 h40)
              exact (bad4 av 1 2 3 34 40 (by decide) h1 h2 h3 h34 h40).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 4 6 7 11 28 (by decide) h4 h6 h7 h11 h28)
              have h36 : c 36 = !d := push0 (fun h36 => bad4 av 1 2 5 28 36 (by decide) h1 h2 h5 h28 h36)
              have h19 : c 19 = !d := push0 (fun h19 => bad4 av 1 3 5 19 28 (by decide) h1 h3 h5 h19 h28)
              exact (bad4 av 4 6 7 19 36 (by decide) h4 h6 h7 h19 h36).elim
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 2 3 6 12 (by decide) h1 h2 h3 h6 h12)
            apply splitAt (c 7) d
            · intro h7
              have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 2 3 7 13 (by decide) h1 h2 h3 h7 h13)
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 2 3 6 7 18 (by decide) h2 h3 h6 h7 h18)
              have h34 : c 34 = d := push1 (fun h34 => bad4 av 4 5 12 13 34 (by decide) h4 h5 h12 h13 h34)
              have h40 : c 40 = d := push1 (fun h40 => bad4 av 4 5 13 18 40 (by decide) h4 h5 h13 h18 h40)
              exact (bad4 av 1 2 3 34 40 (by decide) h1 h2 h3 h34 h40).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 4 5 7 12 28 (by decide) h4 h5 h7 h12 h28)
              have h34 : c 34 = !d := push0 (fun h34 => bad4 av 1 2 3 28 34 (by decide) h1 h2 h3 h28 h34)
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 1 3 6 18 28 (by decide) h1 h3 h6 h18 h28)
              exact (bad4 av 4 5 7 18 34 (by decide) h4 h5 h7 h18 h34).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 2 3 7 13 (by decide) h1 h2 h3 h7 h13)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 4 5 6 13 28 (by decide) h4 h5 h6 h13 h28)
              have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 2 7 28 38 (by decide) h1 h2 h7 h28 h38)
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 2 3 7 16 28 (by decide) h2 h3 h7 h16 h28)
              exact (bad4 av 4 5 13 16 38 (by decide) h4 h5 h13 h16 h38).elim
            · intro h7
              have h22 : c 22 = d := push1 (fun h22 => bad4 av 4 5 6 7 22 (by decide) h4 h5 h6 h7 h22)
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 2 3 16 22 (by decide) h1 h2 h3 h16 h22)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 2 3 22 28 (by decide) h1 h2 h3 h22 h28)
              have h31 : c 31 = d := push1 (fun h31 => bad4 av 4 5 6 16 31 (by decide) h4 h5 h6 h16 h31)
              have h44 : c 44 = d := push1 (fun h44 => bad4 av 4 5 7 28 44 (by decide) h4 h5 h7 h28 h44)
              have h10 : c 10 = d := push1 (fun h10 => bad4 av 5 6 7 10 28 (by decide) h5 h6 h7 h10 h28)
              exact (bad4 av 1 2 10 31 44 (by decide) h1 h2 h10 h31 h44).elim
    · intro h3
      apply splitAt (c 4) d
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 2 4 5 12 (by decide) h1 h2 h4 h5 h12)
          apply splitAt (c 6) d
          · intro h6
            have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 2 4 6 13 (by decide) h1 h2 h4 h6 h13)
            have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 2 5 6 14 (by decide) h1 h2 h5 h6 h14)
            have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 4 5 6 16 (by decide) h1 h4 h5 h6 h16)
            have h17 : c 17 = !d := push0 (fun h17 => bad4 av 2 4 5 6 17 (by decide) h2 h4 h5 h6 h17)
            have h42 : c 42 = d := push1 (fun h42 => bad4 av 3 12 13 14 42 (by decide) h3 h12 h13 h14 h42)
            have h49 : c 49 = d := push1 (fun h49 => bad4 av 3 13 16 17 49 (by decide) h3 h13 h16 h17 h49)
            exact (bad4 av 1 2 4 42 49 (by decide) h1 h2 h4 h42 h49).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 2 4 7 14 (by decide) h1 h2 h4 h7 h14)
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 2 5 7 15 (by decide) h1 h2 h5 h7 h15)
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 2 4 5 7 18 (by decide) h2 h4 h5 h7 h18)
              have h35 : c 35 = d := push1 (fun h35 => bad4 av 3 6 12 14 35 (by decide) h3 h6 h12 h14 h35)
              have h42 : c 42 = d := push1 (fun h42 => bad4 av 3 6 15 18 42 (by decide) h3 h6 h15 h18 h42)
              exact (bad4 av 1 2 4 35 42 (by decide) h1 h2 h4 h35 h42).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 3 6 7 12 28 (by decide) h3 h6 h7 h12 h28)
              have h20 : c 20 = !d := push0 (fun h20 => bad4 av 1 2 5 20 28 (by decide) h1 h2 h5 h20 h28)
              have h36 : c 36 = !d := push0 (fun h36 => bad4 av 1 2 5 28 36 (by decide) h1 h2 h5 h28 h36)
              exact (bad4 av 3 6 7 20 36 (by decide) h3 h6 h7 h20 h36).elim
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 2 4 6 13 (by decide) h1 h2 h4 h6 h13)
            apply splitAt (c 7) d
            · intro h7
              have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 2 4 7 14 (by decide) h1 h2 h4 h7 h14)
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 2 6 7 16 (by decide) h1 h2 h6 h7 h16)
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 1 4 6 7 18 (by decide) h1 h4 h6 h7 h18)
              have h35 : c 35 = d := push1 (fun h35 => bad4 av 3 5 13 14 35 (by decide) h3 h5 h13 h14 h35)
              have h42 : c 42 = d := push1 (fun h42 => bad4 av 3 5 16 18 42 (by decide) h3 h5 h16 h18 h42)
              exact (bad4 av 1 2 4 35 42 (by decide) h1 h2 h4 h35 h42).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 3 5 7 13 28 (by decide) h3 h5 h7 h13 h28)
              have h37 : c 37 = !d := push0 (fun h37 => bad4 av 1 2 6 28 37 (by decide) h1 h2 h6 h28 h37)
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 2 4 6 16 28 (by decide) h2 h4 h6 h16 h28)
              exact (bad4 av 3 5 13 16 37 (by decide) h3 h5 h13 h16 h37).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 2 4 7 14 (by decide) h1 h2 h4 h7 h14)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 3 5 6 14 28 (by decide) h3 h5 h6 h14 h28)
              have h21 : c 21 = !d := push0 (fun h21 => bad4 av 1 2 4 21 28 (by decide) h1 h2 h4 h21 h28)
              have h35 : c 35 = !d := push0 (fun h35 => bad4 av 1 2 4 28 35 (by decide) h1 h2 h4 h28 h35)
              exact (bad4 av 3 5 6 21 35 (by decide) h3 h5 h6 h21 h35).elim
            · intro h7
              have h21 : c 21 = d := push1 (fun h21 => bad4 av 3 5 6 7 21 (by decide) h3 h5 h6 h7 h21)
              have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 2 4 14 21 (by decide) h1 h2 h4 h14 h21)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 2 4 21 28 (by decide) h1 h2 h4 h21 h28)
              exact (bad4 av 3 5 6 14 28 (by decide) h3 h5 h6 h14 h28).elim
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 2 5 6 14 (by decide) h1 h2 h5 h6 h14)
            apply splitAt (c 7) d
            · intro h7
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 2 5 7 15 (by decide) h1 h2 h5 h7 h15)
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 2 6 7 16 (by decide) h1 h2 h6 h7 h16)
              have h19 : c 19 = !d := push0 (fun h19 => bad4 av 1 5 6 7 19 (by decide) h1 h5 h6 h7 h19)
              have h20 : c 20 = !d := push0 (fun h20 => bad4 av 2 5 6 7 20 (by decide) h2 h5 h6 h7 h20)
              have h38 : c 38 = d := push1 (fun h38 => bad4 av 3 4 15 16 38 (by decide) h3 h4 h15 h16 h38)
              have h46 : c 46 = d := push1 (fun h46 => bad4 av 3 4 19 20 46 (by decide) h3 h4 h19 h20 h46)
              exact (bad4 av 1 2 5 38 46 (by decide) h1 h2 h5 h38 h46).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 3 4 7 14 28 (by decide) h3 h4 h7 h14 h28)
              have h36 : c 36 = !d := push0 (fun h36 => bad4 av 1 2 5 28 36 (by decide) h1 h2 h5 h28 h36)
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 2 5 6 15 28 (by decide) h2 h5 h6 h15 h28)
              exact (bad4 av 3 4 14 15 36 (by decide) h3 h4 h14 h15 h36).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 2 5 7 15 (by decide) h1 h2 h5 h7 h15)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 3 4 6 15 28 (by decide) h3 h4 h6 h15 h28)
              have h36 : c 36 = !d := push0 (fun h36 => bad4 av 1 2 5 28 36 (by decide) h1 h2 h5 h28 h36)
              have h14 : c 14 = !d := push0 (fun h14 => bad4 av 2 5 7 14 28 (by decide) h2 h5 h7 h14 h28)
              exact (bad4 av 3 4 14 15 36 (by decide) h3 h4 h14 h15 h36).elim
            · intro h7
              have h20 : c 20 = d := push1 (fun h20 => bad4 av 3 4 6 7 20 (by decide) h3 h4 h6 h7 h20)
              have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 2 5 12 20 (by decide) h1 h2 h5 h12 h20)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 2 5 20 28 (by decide) h1 h2 h5 h20 h28)
              exact (bad4 av 3 6 7 12 28 (by decide) h3 h6 h7 h12 h28).elim
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 2 6 7 16 (by decide) h1 h2 h6 h7 h16)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 3 4 5 16 28 (by decide) h3 h4 h5 h16 h28)
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 1 2 7 18 28 (by decide) h1 h2 h7 h18 h28)
              have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 2 7 28 38 (by decide) h1 h2 h7 h28 h38)
              have h13 : c 13 = !d := push0 (fun h13 => bad4 av 2 6 7 13 28 (by decide) h2 h6 h7 h13 h28)
              exact (bad4 av 3 4 13 18 38 (by decide) h3 h4 h13 h18 h38).elim
            · intro h7
              have h19 : c 19 = d := push1 (fun h19 => bad4 av 3 4 5 7 19 (by decide) h3 h4 h5 h7 h19)
              have h10 : c 10 = !d := push0 (fun h10 => bad4 av 1 2 6 10 19 (by decide) h1 h2 h6 h10 h19)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 2 6 19 28 (by decide) h1 h2 h6 h19 h28)
              have h22 : c 22 = d := push1 (fun h22 => bad4 av 3 4 5 10 22 (by decide) h3 h4 h5 h10 h22)
              have h13 : c 13 = d := push1 (fun h13 => bad4 av 3 5 7 13 28 (by decide) h3 h5 h7 h13 h28)
              exact (bad4 av 1 2 6 13 22 (by decide) h1 h2 h6 h13 h22).elim
          · intro h6
            have h18 : c 18 = d := push1 (fun h18 => bad4 av 3 4 5 6 18 (by decide) h3 h4 h5 h6 h18)
            apply splitAt (c 7) d
            · intro h7
              have h8 : c 8 = !d := push0 (fun h8 => bad4 av 1 2 7 8 18 (by decide) h1 h2 h7 h8 h18)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 2 7 18 28 (by decide) h1 h2 h7 h18 h28)
              have h20 : c 20 = d := push1 (fun h20 => bad4 av 3 4 5 8 20 (by decide) h3 h4 h5 h8 h20)
              have h10 : c 10 = d := push1 (fun h10 => bad4 av 4 6 8 10 28 (by decide) h4 h6 h8 h10 h28)
              exact (bad4 av 1 2 7 10 20 (by decide) h1 h2 h7 h10 h20).elim
            · intro h7
              have h19 : c 19 = d := push1 (fun h19 => bad4 av 3 4 5 7 19 (by decide) h3 h4 h5 h7 h19)
              have h20 : c 20 = d := push1 (fun h20 => bad4 av 3 4 6 7 20 (by decide) h3 h4 h6 h7 h20)
              have h21 : c 21 = d := push1 (fun h21 => bad4 av 3 5 6 7 21 (by decide) h3 h5 h6 h7 h21)
              have h22 : c 22 = d := push1 (fun h22 => bad4 av 4 5 6 7 22 (by decide) h4 h5 h6 h7 h22)
              have h40 : c 40 = !d := push0 (fun h40 => bad4 av 1 2 18 19 40 (by decide) h1 h2 h18 h19 h40)
              have h44 : c 44 = !d := push0 (fun h44 => bad4 av 1 2 19 22 44 (by decide) h1 h2 h19 h22 h44)
              have h45 : c 45 = !d := push0 (fun h45 => bad4 av 1 2 20 22 45 (by decide) h1 h2 h20 h22 h45)
              have h46 : c 46 = !d := push0 (fun h46 => bad4 av 1 2 21 22 46 (by decide) h1 h2 h21 h22 h46)
              have h32 : c 32 = d := push1 (fun h32 => bad4 av 3 4 5 32 44 (by decide) h3 h4 h5 h32 h44)
              have h33 : c 33 = d := push1 (fun h33 => bad4 av 3 4 5 33 45 (by decide) h3 h4 h5 h33 h45)
              have h34 : c 34 = d := push1 (fun h34 => bad4 av 3 4 5 34 46 (by decide) h3 h4 h5 h34 h46)
              have h11 : c 11 = !d := push0 (fun h11 => bad4 av 1 2 11 18 32 (by decide) h1 h2 h11 h18 h32)
              have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 2 12 18 33 (by decide) h1 h2 h12 h18 h33)
              have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 2 13 18 34 (by decide) h1 h2 h13 h18 h34)
              exact (bad4 av 4 11 12 13 40 (by decide) h4 h11 h12 h13 h40).elim
  · intro h2
    apply splitAt (c 3) d
    · intro h3
      apply splitAt (c 4) d
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          have h13 : c 13 = !d := push0 (fun h13 => bad4 av 1 3 4 5 13 (by decide) h1 h3 h4 h5 h13)
          apply splitAt (c 6) d
          · intro h6
            have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 3 4 6 14 (by decide) h1 h3 h4 h6 h14)
            have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 3 5 6 15 (by decide) h1 h3 h5 h6 h15)
            have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 4 5 6 16 (by decide) h1 h4 h5 h6 h16)
            have h18 : c 18 = !d := push0 (fun h18 => bad4 av 3 4 5 6 18 (by decide) h3 h4 h5 h6 h18)
            have h44 : c 44 = d := push1 (fun h44 => bad4 av 2 13 14 15 44 (by decide) h2 h13 h14 h15 h44)
            have h45 : c 45 = d := push1 (fun h45 => bad4 av 2 13 14 16 45 (by decide) h2 h13 h14 h16 h45)
            have h47 : c 47 = d := push1 (fun h47 => bad4 av 2 13 14 18 47 (by decide) h2 h13 h14 h18 h47)
            have h46 : c 46 = d := push1 (fun h46 => bad4 av 2 13 15 16 46 (by decide) h2 h13 h15 h16 h46)
            have h48 : c 48 = d := push1 (fun h48 => bad4 av 2 13 15 18 48 (by decide) h2 h13 h15 h18 h48)
            have h49 : c 49 = d := push1 (fun h49 => bad4 av 2 13 16 18 49 (by decide) h2 h13 h16 h18 h49)
            have h50 : c 50 = d := push1 (fun h50 => bad4 av 2 14 16 18 50 (by decide) h2 h14 h16 h18 h50)
            have h51 : c 51 = d := push1 (fun h51 => bad4 av 2 15 16 18 51 (by decide) h2 h15 h16 h18 h51)
            have h36 : c 36 = !d := push0 (fun h36 => bad4 av 1 3 4 36 44 (by decide) h1 h3 h4 h36 h44)
            have h37 : c 37 = !d := push0 (fun h37 => bad4 av 1 3 4 37 45 (by decide) h1 h3 h4 h37 h45)
            have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 3 4 38 46 (by decide) h1 h3 h4 h38 h46)
            have h39 : c 39 = !d := push0 (fun h39 => bad4 av 1 3 4 39 47 (by decide) h1 h3 h4 h39 h47)
            have h40 : c 40 = !d := push0 (fun h40 => bad4 av 1 3 4 40 48 (by decide) h1 h3 h4 h40 h48)
            have h41 : c 41 = !d := push0 (fun h41 => bad4 av 1 3 4 41 49 (by decide) h1 h3 h4 h41 h49)
            have h42 : c 42 = !d := push0 (fun h42 => bad4 av 1 3 4 42 50 (by decide) h1 h3 h4 h42 h50)
            have h43 : c 43 = !d := push0 (fun h43 => bad4 av 1 3 4 43 51 (by decide) h1 h3 h4 h43 h51)
            have h35 : c 35 = !d := push0 (fun h35 => bad4 av 1 3 5 35 44 (by decide) h1 h3 h5 h35 h44)
            have h34 : c 34 = !d := push0 (fun h34 => bad4 av 1 3 6 34 44 (by decide) h1 h3 h6 h34 h44)
            have h33 : c 33 = !d := push0 (fun h33 => bad4 av 1 4 6 33 44 (by decide) h1 h4 h6 h33 h44)
            have h32 : c 32 = !d := push0 (fun h32 => bad4 av 1 5 6 32 44 (by decide) h1 h5 h6 h32 h44)
            have h31 : c 31 = !d := push0 (fun h31 => bad4 av 3 4 6 31 44 (by decide) h3 h4 h6 h31 h44)
            have h30 : c 30 = !d := push0 (fun h30 => bad4 av 3 5 6 30 44 (by decide) h3 h5 h6 h30 h44)
            have h29 : c 29 = !d := push0 (fun h29 => bad4 av 4 5 6 29 44 (by decide) h4 h5 h6 h29 h44)
            have h7 : c 7 = d := push1 (fun h7 => bad4 av 2 7 13 14 36 (by decide) h2 h7 h13 h14 h36)
            have h8 : c 8 = d := push1 (fun h8 => bad4 av 2 8 13 14 37 (by decide) h2 h8 h13 h14 h37)
            have h9 : c 9 = d := push1 (fun h9 => bad4 av 2 9 13 14 38 (by decide) h2 h9 h13 h14 h38)
            have h10 : c 10 = d := push1 (fun h10 => bad4 av 2 10 13 14 39 (by decide) h2 h10 h13 h14 h39)
            have h11 : c 11 = d := push1 (fun h11 => bad4 av 2 11 13 14 40 (by decide) h2 h11 h13 h14 h40)
            have h12 : c 12 = d := push1 (fun h12 => bad4 av 2 12 13 14 41 (by decide) h2 h12 h13 h14 h41)
            have h17 : c 17 = !d := push0 (fun h17 => bad4 av 1 3 4 9 17 (by decide) h1 h3 h4 h9 h17)
            have h19 : c 19 = !d := push0 (fun h19 => bad4 av 1 3 4 11 19 (by decide) h1 h3 h4 h11 h19)
            have h20 : c 20 = !d := push0 (fun h20 => bad4 av 1 3 4 12 20 (by decide) h1 h3 h4 h12 h20)
            have h21 : c 21 = !d := push0 (fun h21 => bad4 av 1 3 5 12 21 (by decide) h1 h3 h5 h12 h21)
            have h22 : c 22 = !d := push0 (fun h22 => bad4 av 1 3 6 12 22 (by decide) h1 h3 h6 h12 h22)
            have h23 : c 23 = !d := push0 (fun h23 => bad4 av 1 3 7 12 23 (by decide) h1 h3 h7 h12 h23)
            have h24 : c 24 = !d := push0 (fun h24 => bad4 av 1 3 8 12 24 (by decide) h1 h3 h8 h12 h24)
            have h25 : c 25 = !d := push0 (fun h25 => bad4 av 1 3 9 12 25 (by decide) h1 h3 h9 h12 h25)
            have h26 : c 26 = !d := push0 (fun h26 => bad4 av 1 3 10 12 26 (by decide) h1 h3 h10 h12 h26)
            have h27 : c 27 = !d := push0 (fun h27 => bad4 av 1 3 11 12 27 (by decide) h1 h3 h11 h12 h27)
            have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 3 12 28 44 (by decide) h1 h3 h12 h28 h44)
            right; left; intro i lo hi
            interval_cases i <;> assumption
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 3 4 7 15 (by decide) h1 h3 h4 h7 h15)
              have h17 : c 17 = !d := push0 (fun h17 => bad4 av 1 4 5 7 17 (by decide) h1 h4 h5 h7 h17)
              have h19 : c 19 = !d := push0 (fun h19 => bad4 av 3 4 5 7 19 (by decide) h3 h4 h5 h7 h19)
              have h36 : c 36 = d := push1 (fun h36 => bad4 av 2 6 13 15 36 (by decide) h2 h6 h13 h15 h36)
              have h44 : c 44 = d := push1 (fun h44 => bad4 av 2 6 17 19 44 (by decide) h2 h6 h17 h19 h44)
              exact (bad4 av 1 3 4 36 44 (by decide) h1 h3 h4 h36 h44).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 6 7 13 28 (by decide) h2 h6 h7 h13 h28)
              have h37 : c 37 = !d := push0 (fun h37 => bad4 av 1 3 5 28 37 (by decide) h1 h3 h5 h28 h37)
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 3 4 5 16 28 (by decide) h3 h4 h5 h16 h28)
              exact (bad4 av 2 6 13 16 37 (by decide) h2 h6 h13 h16 h37).elim
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 3 4 6 14 (by decide) h1 h3 h4 h6 h14)
            apply splitAt (c 7) d
            · intro h7
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 3 4 7 15 (by decide) h1 h3 h4 h7 h15)
              have h17 : c 17 = !d := push0 (fun h17 => bad4 av 1 3 6 7 17 (by decide) h1 h3 h6 h7 h17)
              have h20 : c 20 = !d := push0 (fun h20 => bad4 av 3 4 6 7 20 (by decide) h3 h4 h6 h7 h20)
              have h36 : c 36 = d := push1 (fun h36 => bad4 av 2 5 14 15 36 (by decide) h2 h5 h14 h15 h36)
              have h44 : c 44 = d := push1 (fun h44 => bad4 av 2 5 17 20 44 (by decide) h2 h5 h17 h20 h44)
              exact (bad4 av 1 3 4 36 44 (by decide) h1 h3 h4 h36 h44).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 5 7 14 28 (by decide) h2 h5 h7 h14 h28)
              have h36 : c 36 = !d := push0 (fun h36 => bad4 av 1 3 4 28 36 (by decide) h1 h3 h4 h28 h36)
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 3 4 6 15 28 (by decide) h3 h4 h6 h15 h28)
              exact (bad4 av 2 5 14 15 36 (by decide) h2 h5 h14 h15 h36).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 3 4 7 15 (by decide) h1 h3 h4 h7 h15)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 5 6 15 28 (by decide) h2 h5 h6 h15 h28)
              have h36 : c 36 = !d := push0 (fun h36 => bad4 av 1 3 4 28 36 (by decide) h1 h3 h4 h28 h36)
              have h14 : c 14 = !d := push0 (fun h14 => bad4 av 3 4 7 14 28 (by decide) h3 h4 h7 h14 h28)
              exact (bad4 av 2 5 14 15 36 (by decide) h2 h5 h14 h15 h36).elim
            · intro h7
              have h20 : c 20 = d := push1 (fun h20 => bad4 av 2 5 6 7 20 (by decide) h2 h5 h6 h7 h20)
              have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 3 4 12 20 (by decide) h1 h3 h4 h12 h20)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 3 4 20 28 (by decide) h1 h3 h4 h20 h28)
              have h41 : c 41 = d := push1 (fun h41 => bad4 av 2 5 6 28 41 (by decide) h2 h5 h6 h28 h41)
              have h49 : c 49 = d := push1 (fun h49 => bad4 av 2 7 12 28 49 (by decide) h2 h7 h12 h28 h49)
              exact (bad4 av 1 3 4 41 49 (by decide) h1 h3 h4 h41 h49).elim
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 3 5 6 15 (by decide) h1 h3 h5 h6 h15)
            apply splitAt (c 7) d
            · intro h7
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 3 5 7 16 (by decide) h1 h3 h5 h7 h16)
              have h19 : c 19 = !d := push0 (fun h19 => bad4 av 1 5 6 7 19 (by decide) h1 h5 h6 h7 h19)
              have h21 : c 21 = !d := push0 (fun h21 => bad4 av 3 5 6 7 21 (by decide) h3 h5 h6 h7 h21)
              have h37 : c 37 = d := push1 (fun h37 => bad4 av 2 4 15 16 37 (by decide) h2 h4 h15 h16 h37)
              have h46 : c 46 = d := push1 (fun h46 => bad4 av 2 4 19 21 46 (by decide) h2 h4 h19 h21 h46)
              exact (bad4 av 1 3 5 37 46 (by decide) h1 h3 h5 h37 h46).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 4 7 15 28 (by decide) h2 h4 h7 h15 h28)
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 1 3 6 18 28 (by decide) h1 h3 h6 h18 h28)
              have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 3 6 28 38 (by decide) h1 h3 h6 h28 h38)
              have h14 : c 14 = !d := push0 (fun h14 => bad4 av 3 5 6 14 28 (by decide) h3 h5 h6 h14 h28)
              exact (bad4 av 2 4 14 18 38 (by decide) h2 h4 h14 h18 h38).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 3 5 7 16 (by decide) h1 h3 h5 h7 h16)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 4 6 16 28 (by decide) h2 h4 h6 h16 h28)
              have h37 : c 37 = !d := push0 (fun h37 => bad4 av 1 3 5 28 37 (by decide) h1 h3 h5 h28 h37)
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 5 7 15 28 (by decide) h1 h5 h7 h15 h28)
              exact (bad4 av 2 4 15 16 37 (by decide) h2 h4 h15 h16 h37).elim
            · intro h7
              have h19 : c 19 = d := push1 (fun h19 => bad4 av 2 4 6 7 19 (by decide) h2 h4 h6 h7 h19)
              have h10 : c 10 = !d := push0 (fun h10 => bad4 av 1 3 5 10 19 (by decide) h1 h3 h5 h10 h19)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 3 5 19 28 (by decide) h1 h3 h5 h19 h28)
              have h22 : c 22 = d := push1 (fun h22 => bad4 av 2 4 6 10 22 (by decide) h2 h4 h6 h10 h22)
              have h13 : c 13 = d := push1 (fun h13 => bad4 av 2 6 7 13 28 (by decide) h2 h6 h7 h13 h28)
              exact (bad4 av 1 3 5 13 22 (by decide) h1 h3 h5 h13 h22).elim
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h17 : c 17 = !d := push0 (fun h17 => bad4 av 1 3 6 7 17 (by decide) h1 h3 h6 h7 h17)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 4 5 17 28 (by decide) h2 h4 h5 h17 h28)
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 1 3 6 18 28 (by decide) h1 h3 h6 h18 h28)
              have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 3 6 28 38 (by decide) h1 h3 h6 h28 h38)
              have h14 : c 14 = !d := push0 (fun h14 => bad4 av 1 6 7 14 28 (by decide) h1 h6 h7 h14 h28)
              exact (bad4 av 2 4 14 18 38 (by decide) h2 h4 h14 h18 h38).elim
            · intro h7
              have h18 : c 18 = d := push1 (fun h18 => bad4 av 2 4 5 7 18 (by decide) h2 h4 h5 h7 h18)
              have h8 : c 8 = !d := push0 (fun h8 => bad4 av 1 3 6 8 18 (by decide) h1 h3 h6 h8 h18)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 3 6 18 28 (by decide) h1 h3 h6 h18 h28)
              have h19 : c 19 = d := push1 (fun h19 => bad4 av 2 4 5 8 19 (by decide) h2 h4 h5 h8 h19)
              have h9 : c 9 = d := push1 (fun h9 => bad4 av 4 7 8 9 28 (by decide) h4 h7 h8 h9 h28)
              exact (bad4 av 1 3 6 9 19 (by decide) h1 h3 h6 h9 h19).elim
          · intro h6
            have h17 : c 17 = d := push1 (fun h17 => bad4 av 2 4 5 6 17 (by decide) h2 h4 h5 h6 h17)
            apply splitAt (c 7) d
            · intro h7
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 3 7 17 28 (by decide) h1 h3 h7 h17 h28)
              have h39 : c 39 = d := push1 (fun h39 => bad4 av 2 4 5 28 39 (by decide) h2 h4 h5 h28 h39)
              have h16 : c 16 = d := push1 (fun h16 => bad4 av 2 4 6 16 28 (by decide) h2 h4 h6 h16 h28)
              have h15 : c 15 = d := push1 (fun h15 => bad4 av 2 5 6 15 28 (by decide) h2 h5 h6 h15 h28)
              exact (bad4 av 1 7 15 16 39 (by decide) h1 h7 h15 h16 h39).elim
            · intro h7
              have h18 : c 18 = d := push1 (fun h18 => bad4 av 2 4 5 7 18 (by decide) h2 h4 h5 h7 h18)
              have h19 : c 19 = d := push1 (fun h19 => bad4 av 2 4 6 7 19 (by decide) h2 h4 h6 h7 h19)
              have h39 : c 39 = !d := push0 (fun h39 => bad4 av 1 3 17 18 39 (by decide) h1 h3 h17 h18 h39)
              have h40 : c 40 = !d := push0 (fun h40 => bad4 av 1 3 17 19 40 (by decide) h1 h3 h17 h19 h40)
              have h29 : c 29 = d := push1 (fun h29 => bad4 av 2 4 5 29 40 (by decide) h2 h4 h5 h29 h40)
              have h50 : c 50 = d := push1 (fun h50 => bad4 av 2 4 5 39 50 (by decide) h2 h4 h5 h39 h50)
              exact (bad4 av 1 3 17 29 50 (by decide) h1 h3 h17 h29 h50).elim
    · intro h3
      apply splitAt (c 4) d
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            have h16 : c 16 = !d := push0 (fun h16 => bad4 av 1 4 5 6 16 (by decide) h1 h4 h5 h6 h16)
            apply splitAt (c 7) d
            · intro h7
              have h17 : c 17 = !d := push0 (fun h17 => bad4 av 1 4 5 7 17 (by decide) h1 h4 h5 h7 h17)
              have h38 : c 38 = d := push1 (fun h38 => bad4 av 2 3 16 17 38 (by decide) h2 h3 h16 h17 h38)
              have h48 : c 48 = !d := push0 (fun h48 => bad4 av 1 4 5 38 48 (by decide) h1 h4 h5 h38 h48)
              have h27 : c 27 = !d := push0 (fun h27 => bad4 av 1 4 6 27 38 (by decide) h1 h4 h6 h27 h38)
              exact (bad4 av 2 3 16 27 48 (by decide) h2 h3 h16 h27 h48).elim
            · intro h7
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 3 7 16 28 (by decide) h2 h3 h7 h16 h28)
              have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 4 5 28 38 (by decide) h1 h4 h5 h28 h38)
              have h17 : c 17 = !d := push0 (fun h17 => bad4 av 1 4 6 17 28 (by decide) h1 h4 h6 h17 h28)
              exact (bad4 av 2 3 16 17 38 (by decide) h2 h3 h16 h17 h38).elim
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h17 : c 17 = !d := push0 (fun h17 => bad4 av 1 4 5 7 17 (by decide) h1 h4 h5 h7 h17)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 3 6 17 28 (by decide) h2 h3 h6 h17 h28)
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 1 4 5 18 28 (by decide) h1 h4 h5 h18 h28)
              have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 4 5 28 38 (by decide) h1 h4 h5 h28 h38)
              have h15 : c 15 = !d := push0 (fun h15 => bad4 av 1 5 7 15 28 (by decide) h1 h5 h7 h15 h28)
              exact (bad4 av 2 3 15 18 38 (by decide) h2 h3 h15 h18 h38).elim
            · intro h7
              have h18 : c 18 = d := push1 (fun h18 => bad4 av 2 3 6 7 18 (by decide) h2 h3 h6 h7 h18)
              have h8 : c 8 = !d := push0 (fun h8 => bad4 av 1 4 5 8 18 (by decide) h1 h4 h5 h8 h18)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 4 5 18 28 (by decide) h1 h4 h5 h18 h28)
              have h20 : c 20 = d := push1 (fun h20 => bad4 av 2 3 7 8 20 (by decide) h2 h3 h7 h8 h20)
              have h10 : c 10 = d := push1 (fun h10 => bad4 av 3 7 8 10 28 (by decide) h3 h7 h8 h10 h28)
              exact (bad4 av 1 4 5 10 20 (by decide) h1 h4 h5 h10 h20).elim
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h18 : c 18 = !d := push0 (fun h18 => bad4 av 1 4 6 7 18 (by decide) h1 h4 h6 h7 h18)
              have h8 : c 8 = d := push1 (fun h8 => bad4 av 2 3 5 8 18 (by decide) h2 h3 h5 h8 h18)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 3 5 18 28 (by decide) h2 h3 h5 h18 h28)
              have h19 : c 19 = !d := push0 (fun h19 => bad4 av 1 4 6 8 19 (by decide) h1 h4 h6 h8 h19)
              have h9 : c 9 = !d := push0 (fun h9 => bad4 av 4 7 8 9 28 (by decide) h4 h7 h8 h9 h28)
              exact (bad4 av 2 3 5 9 19 (by decide) h2 h3 h5 h9 h19).elim
            · intro h7
              have h17 : c 17 = d := push1 (fun h17 => bad4 av 2 3 5 7 17 (by decide) h2 h3 h5 h7 h17)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 4 6 17 28 (by decide) h1 h4 h6 h17 h28)
              have h38 : c 38 = d := push1 (fun h38 => bad4 av 2 3 5 28 38 (by decide) h2 h3 h5 h28 h38)
              have h16 : c 16 = d := push1 (fun h16 => bad4 av 2 3 7 16 28 (by decide) h2 h3 h7 h16 h28)
              exact (bad4 av 1 4 16 17 38 (by decide) h1 h4 h16 h17 h38).elim
          · intro h6
            have h16 : c 16 = d := push1 (fun h16 => bad4 av 2 3 5 6 16 (by decide) h2 h3 h5 h6 h16)
            apply splitAt (c 7) d
            · intro h7
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 4 7 16 28 (by decide) h1 h4 h7 h16 h28)
              have h18 : c 18 = d := push1 (fun h18 => bad4 av 2 3 5 18 28 (by decide) h2 h3 h5 h18 h28)
              have h38 : c 38 = d := push1 (fun h38 => bad4 av 2 3 5 28 38 (by decide) h2 h3 h5 h28 h38)
              have h15 : c 15 = d := push1 (fun h15 => bad4 av 2 5 6 15 28 (by decide) h2 h5 h6 h15 h28)
              exact (bad4 av 1 4 15 18 38 (by decide) h1 h4 h15 h18 h38).elim
            · intro h7
              have h17 : c 17 = d := push1 (fun h17 => bad4 av 2 3 5 7 17 (by decide) h2 h3 h5 h7 h17)
              have h38 : c 38 = !d := push0 (fun h38 => bad4 av 1 4 16 17 38 (by decide) h1 h4 h16 h17 h38)
              have h48 : c 48 = d := push1 (fun h48 => bad4 av 2 3 5 38 48 (by decide) h2 h3 h5 h38 h48)
              have h27 : c 27 = d := push1 (fun h27 => bad4 av 2 3 6 27 38 (by decide) h2 h3 h6 h27 h38)
              exact (bad4 av 1 4 16 27 48 (by decide) h1 h4 h16 h27 h48).elim
      · intro h4
        apply splitAt (c 5) d
        · intro h5
          apply splitAt (c 6) d
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h19 : c 19 = !d := push0 (fun h19 => bad4 av 1 5 6 7 19 (by decide) h1 h5 h6 h7 h19)
              have h10 : c 10 = d := push1 (fun h10 => bad4 av 2 3 4 10 19 (by decide) h2 h3 h4 h10 h19)
              have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 3 4 19 28 (by decide) h2 h3 h4 h19 h28)
              exact (bad4 av 5 6 7 10 28 (by decide) h5 h6 h7 h10 h28).elim
            · intro h7
              have h16 : c 16 = d := push1 (fun h16 => bad4 av 2 3 4 7 16 (by decide) h2 h3 h4 h7 h16)
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 5 6 16 28 (by decide) h1 h5 h6 h16 h28)
              have h37 : c 37 = d := push1 (fun h37 => bad4 av 2 3 4 28 37 (by decide) h2 h3 h4 h28 h37)
              have h15 : c 15 = d := push1 (fun h15 => bad4 av 2 4 7 15 28 (by decide) h2 h4 h7 h15 h28)
              exact (bad4 av 1 5 15 16 37 (by decide) h1 h5 h15 h16 h37).elim
          · intro h6
            have h15 : c 15 = d := push1 (fun h15 => bad4 av 2 3 4 6 15 (by decide) h2 h3 h4 h6 h15)
            apply splitAt (c 7) d
            · intro h7
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 5 7 15 28 (by decide) h1 h5 h7 h15 h28)
              have h37 : c 37 = d := push1 (fun h37 => bad4 av 2 3 4 28 37 (by decide) h2 h3 h4 h28 h37)
              have h16 : c 16 = d := push1 (fun h16 => bad4 av 2 4 6 16 28 (by decide) h2 h4 h6 h16 h28)
              exact (bad4 av 1 5 15 16 37 (by decide) h1 h5 h15 h16 h37).elim
            · intro h7
              have h16 : c 16 = d := push1 (fun h16 => bad4 av 2 3 4 7 16 (by decide) h2 h3 h4 h7 h16)
              have h18 : c 18 = d := push1 (fun h18 => bad4 av 2 3 6 7 18 (by decide) h2 h3 h6 h7 h18)
              have h20 : c 20 = d := push1 (fun h20 => bad4 av 3 4 6 7 20 (by decide) h3 h4 h6 h7 h20)
              have h41 : c 41 = !d := push0 (fun h41 => bad4 av 1 5 15 20 41 (by decide) h1 h5 h15 h20 h41)
              have h50 : c 50 = !d := push0 (fun h50 => bad4 av 1 15 16 18 50 (by decide) h1 h15 h16 h18 h50)
              exact (bad4 av 2 3 4 41 50 (by decide) h2 h3 h4 h41 h50).elim
        · intro h5
          have h14 : c 14 = d := push1 (fun h14 => bad4 av 2 3 4 5 14 (by decide) h2 h3 h4 h5 h14)
          apply splitAt (c 6) d
          · intro h6
            apply splitAt (c 7) d
            · intro h7
              have h28 : c 28 = !d := push0 (fun h28 => bad4 av 1 6 7 14 28 (by decide) h1 h6 h7 h14 h28)
              have h37 : c 37 = d := push1 (fun h37 => bad4 av 2 3 4 28 37 (by decide) h2 h3 h4 h28 h37)
              have h16 : c 16 = d := push1 (fun h16 => bad4 av 3 4 5 16 28 (by decide) h3 h4 h5 h16 h28)
              exact (bad4 av 1 6 14 16 37 (by decide) h1 h6 h14 h16 h37).elim
            · intro h7
              have h16 : c 16 = d := push1 (fun h16 => bad4 av 2 3 4 7 16 (by decide) h2 h3 h4 h7 h16)
              have h17 : c 17 = d := push1 (fun h17 => bad4 av 2 3 5 7 17 (by decide) h2 h3 h5 h7 h17)
              have h18 : c 18 = d := push1 (fun h18 => bad4 av 2 4 5 7 18 (by decide) h2 h4 h5 h7 h18)
              have h39 : c 39 = !d := push0 (fun h39 => bad4 av 1 6 14 18 39 (by decide) h1 h6 h14 h18 h39)
              have h48 : c 48 = !d := push0 (fun h48 => bad4 av 1 14 16 17 48 (by decide) h1 h14 h16 h17 h48)
              exact (bad4 av 2 3 4 39 48 (by decide) h2 h3 h4 h39 h48).elim
          · intro h6
            have h15 : c 15 = d := push1 (fun h15 => bad4 av 2 3 4 6 15 (by decide) h2 h3 h4 h6 h15)
            have h16 : c 16 = d := push1 (fun h16 => bad4 av 2 3 5 6 16 (by decide) h2 h3 h5 h6 h16)
            have h17 : c 17 = d := push1 (fun h17 => bad4 av 2 4 5 6 17 (by decide) h2 h4 h5 h6 h17)
            have h18 : c 18 = d := push1 (fun h18 => bad4 av 3 4 5 6 18 (by decide) h3 h4 h5 h6 h18)
            have h46 : c 46 = !d := push0 (fun h46 => bad4 av 1 14 15 16 46 (by decide) h1 h14 h15 h16 h46)
            have h47 : c 47 = !d := push0 (fun h47 => bad4 av 1 14 15 17 47 (by decide) h1 h14 h15 h17 h47)
            have h48 : c 48 = !d := push0 (fun h48 => bad4 av 1 14 15 18 48 (by decide) h1 h14 h15 h18 h48)
            have h49 : c 49 = !d := push0 (fun h49 => bad4 av 1 14 16 18 49 (by decide) h1 h14 h16 h18 h49)
            have h50 : c 50 = !d := push0 (fun h50 => bad4 av 1 14 17 18 50 (by decide) h1 h14 h17 h18 h50)
            have h51 : c 51 = !d := push0 (fun h51 => bad4 av 1 15 17 18 51 (by decide) h1 h15 h17 h18 h51)
            have h37 : c 37 = d := push1 (fun h37 => bad4 av 2 3 4 37 46 (by decide) h2 h3 h4 h37 h46)
            have h38 : c 38 = d := push1 (fun h38 => bad4 av 2 3 4 38 47 (by decide) h2 h3 h4 h38 h47)
            have h39 : c 39 = d := push1 (fun h39 => bad4 av 2 3 4 39 48 (by decide) h2 h3 h4 h39 h48)
            have h40 : c 40 = d := push1 (fun h40 => bad4 av 2 3 4 40 49 (by decide) h2 h3 h4 h40 h49)
            have h41 : c 41 = d := push1 (fun h41 => bad4 av 2 3 4 41 50 (by decide) h2 h3 h4 h41 h50)
            have h42 : c 42 = d := push1 (fun h42 => bad4 av 2 3 4 42 51 (by decide) h2 h3 h4 h42 h51)
            have h36 : c 36 = d := push1 (fun h36 => bad4 av 2 3 5 36 46 (by decide) h2 h3 h5 h36 h46)
            have h35 : c 35 = d := push1 (fun h35 => bad4 av 2 3 6 35 46 (by decide) h2 h3 h6 h35 h46)
            have h34 : c 34 = d := push1 (fun h34 => bad4 av 2 4 6 34 46 (by decide) h2 h4 h6 h34 h46)
            have h33 : c 33 = d := push1 (fun h33 => bad4 av 2 5 6 33 46 (by decide) h2 h5 h6 h33 h46)
            have h32 : c 32 = d := push1 (fun h32 => bad4 av 3 5 6 32 46 (by decide) h3 h5 h6 h32 h46)
            have h31 : c 31 = d := push1 (fun h31 => bad4 av 4 5 6 31 46 (by decide) h4 h5 h6 h31 h46)
            have h7 : c 7 = !d := push0 (fun h7 => bad4 av 1 7 14 15 37 (by decide) h1 h7 h14 h15 h37)
            have h8 : c 8 = !d := push0 (fun h8 => bad4 av 1 8 14 15 38 (by decide) h1 h8 h14 h15 h38)
            have h9 : c 9 = !d := push0 (fun h9 => bad4 av 1 9 14 15 39 (by decide) h1 h9 h14 h15 h39)
            have h10 : c 10 = !d := push0 (fun h10 => bad4 av 1 10 14 15 40 (by decide) h1 h10 h14 h15 h40)
            have h11 : c 11 = !d := push0 (fun h11 => bad4 av 1 11 14 15 41 (by decide) h1 h11 h14 h15 h41)
            have h12 : c 12 = !d := push0 (fun h12 => bad4 av 1 12 14 15 42 (by decide) h1 h12 h14 h15 h42)
            have h19 : c 19 = d := push1 (fun h19 => bad4 av 2 3 4 10 19 (by decide) h2 h3 h4 h10 h19)
            have h20 : c 20 = d := push1 (fun h20 => bad4 av 2 3 4 11 20 (by decide) h2 h3 h4 h11 h20)
            have h21 : c 21 = d := push1 (fun h21 => bad4 av 2 3 4 12 21 (by decide) h2 h3 h4 h12 h21)
            have h22 : c 22 = d := push1 (fun h22 => bad4 av 2 3 5 12 22 (by decide) h2 h3 h5 h12 h22)
            have h23 : c 23 = d := push1 (fun h23 => bad4 av 2 3 6 12 23 (by decide) h2 h3 h6 h12 h23)
            have h24 : c 24 = d := push1 (fun h24 => bad4 av 2 3 7 12 24 (by decide) h2 h3 h7 h12 h24)
            have h25 : c 25 = d := push1 (fun h25 => bad4 av 2 3 8 12 25 (by decide) h2 h3 h8 h12 h25)
            have h26 : c 26 = d := push1 (fun h26 => bad4 av 2 3 9 12 26 (by decide) h2 h3 h9 h12 h26)
            have h27 : c 27 = d := push1 (fun h27 => bad4 av 2 3 10 12 27 (by decide) h2 h3 h10 h12 h27)
            have h28 : c 28 = d := push1 (fun h28 => bad4 av 2 3 11 12 28 (by decide) h2 h3 h11 h12 h28)
            have h30 : c 30 = d := push1 (fun h30 => bad4 av 2 3 11 30 46 (by decide) h2 h3 h11 h30 h46)
            have h29 : c 29 = d := push1 (fun h29 => bad4 av 2 3 12 29 46 (by decide) h2 h3 h12 h29 h46)
            have h13 : c 13 = d := push1 (fun h13 => bad4 av 10 11 12 13 46 (by decide) h10 h11 h12 h13 h46)
            have h43 : c 43 = !d := push0 (fun h43 => bad4 av 1 13 14 15 43 (by decide) h1 h13 h14 h15 h43)
            have h44 : c 44 = !d := push0 (fun h44 => bad4 av 1 13 14 16 44 (by decide) h1 h13 h14 h16 h44)
            have h45 : c 45 = !d := push0 (fun h45 => bad4 av 1 13 14 17 45 (by decide) h1 h13 h14 h17 h45)
            right; right; intro i lo hi
            interval_cases i <;> assumption

theorem rigid_three (c : Colouring) :
    Avoid c 3 23 ↔ ∃ d, Matches 23 c word3 d := by
  refine ⟨pattern3 c,?_⟩
  rintro ⟨d,h⟩
  exact h.avoid valid3 (by decide)

theorem rigid_four (c : Colouring) :
    Avoid c 4 51 ↔ ∃ d,
      Matches 51 c word4A d ∨ Matches 51 c word4B d ∨ Matches 51 c word4C d := by
  refine ⟨pattern4 c,?_⟩
  rintro ⟨d,h|h|h⟩
  · exact h.avoid valid4A (by decide)
  · exact h.avoid valid4B (by decide)
  · exact h.avoid valid4C (by decide)

theorem no3 (c : Colouring) (av : Avoid c 3 24) : False := by
  have sub : Avoid c 3 23 := fun d s cs col top => av d s cs col (by omega)
  obtain ⟨d,h⟩ := pattern3 c sub
  · apply splitAt (c 24) d
    · intro z
      exact bad3 av 1 2 21 24 (by decide)
        (h 1 (by decide) (by decide))
        (h 2 (by decide) (by decide))
        (h 21 (by decide) (by decide)) z
    · intro z
      exact bad3 av 6 7 11 24 (by decide)
        (h 6 (by decide) (by decide))
        (h 7 (by decide) (by decide))
        (h 11 (by decide) (by decide)) z

theorem no4 (c : Colouring) (av : Avoid c 4 52) : False := by
  have sub : Avoid c 4 51 := fun d s cs col top => av d s cs col (by omega)
  obtain ⟨d,h|h|h⟩ := pattern4 c sub
  · apply splitAt (c 52) d
    · intro z
      exact bad4 av 1 2 3 46 52 (by decide)
        (h 1 (by decide) (by decide))
        (h 2 (by decide) (by decide))
        (h 3 (by decide) (by decide))
        (h 46 (by decide) (by decide)) z
    · intro z
      exact bad4 av 10 11 12 19 52 (by decide)
        (h 10 (by decide) (by decide))
        (h 11 (by decide) (by decide))
        (h 12 (by decide) (by decide))
        (h 19 (by decide) (by decide)) z
  · apply splitAt (c 52) d
    · intro z
      exact bad4 av 1 3 4 44 52 (by decide)
        (h 1 (by decide) (by decide))
        (h 3 (by decide) (by decide))
        (h 4 (by decide) (by decide))
        (h 44 (by decide) (by decide)) z
    · intro z
      exact bad4 av 2 13 14 23 52 (by decide)
        (h 2 (by decide) (by decide))
        (h 13 (by decide) (by decide))
        (h 14 (by decide) (by decide))
        (h 23 (by decide) (by decide)) z
  · apply splitAt (c 52) d
    · intro z
      exact bad4 av 1 13 14 24 52 (by decide)
        (h 1 (by decide) (by decide))
        (h 13 (by decide) (by decide))
        (h 14 (by decide) (by decide))
        (h 24 (by decide) (by decide)) z
    · intro z
      exact bad4 av 2 3 4 43 52 (by decide)
        (h 2 (by decide) (by decide))
        (h 3 (by decide) (by decide))
        (h 4 (by decide) (by decide))
        (h 43 (by decide) (by decide)) z

end WeakSchur.Tiny
