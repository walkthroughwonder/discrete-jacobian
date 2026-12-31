# Rules with symmetries: programs and lists

The text is [../../SYMMETRY.md](../../SYMMETRY.md). Everything runs in this folder. The Python programs need pynauty and numpy (`pip install pynauty numpy`), `closed.cpp` needs the source of nauty 2.8.

**Unpack the lists**

    tar xf rules-3-to-6-edges.tar.xz
    tar xf loops-5-and-6-edges.tar.xz

**Rules without loops**

    g++ -O3 -march=native -std=c++17 -o two two.cpp
    ./two 5 0 1 30 > my-rules-5.txt                       the search; must agree with rules-5.txt (3, 4, 5, 6 edges)
    ./two 7 0 2 30 > a.txt & ./two 7 1 2 30 > b.txt       seven edges in two halves, about a minute, 500 MB
    python3 check_lists.py 5 rules-5.txt                  the second check for 3, 4, 5 or 6 edges
    python3 check_seven.py run a.txt a.npz                the second check for seven edges, about 15 minutes for each half
    python3 check_seven.py run b.txt b.npz
    python3 check_seven.py join a.npz b.npz
    python3 check_pictures.py seven_special.txt           the 43 rules that two.cpp leaves open
    python3 general_arguments.py rules-3.txt rules-4.txt rules-5.txt rules-6.txt

A line reads `rule | loops 0 vertices n aut a | argument`. The arguments: `C` Lemma A with the given leaves (`c>1` is one leaf whose edge leaves c, `a<2` are two leaves whose edges enter a), with more symmetries (`count`) or one mark; `M` Theorem 3 with X = L and one letter for the tail at each vertex; `G` grading; `rev` the argument for the reverse rule.

**Rules with loops**

    N=/path/to/nauty
    gcc -O3 -I$N -c canon.c && g++ -O3 -std=c++17 -o closed closed.cpp canon.o $N/nauty.a
    echo "ab ac aa -> ab ac bb" | ./closed 3 1 400000     graphs with up to 3 more edges, loops allowed, at most 400000 graphs
    python3 check_loops.py 5 loops-5.txt
    python3 check_loops.py 6 loops-6.txt                  about a minute

**Very many leaves (Theorem 2′)**

    tar xf limit-4-to-6-edges.tar.xz
    python3 check_limit.py limit-6.txt                    the second check, a few seconds, needs neither nauty nor numpy
    g++ -O2 -std=c++17 -o limit limit.cpp
    ./limit 4 all < rules-6.txt > my-limit-6.txt          the search, for any list of rules

    python3 rest.py rules-6.txt limit-6.txt               what the remaining rules need, about half a minute, needs pynauty

A line ends with `#` and the places: `a>` stands for sink leaves at a, `a<` for source leaves at a, `a>2` for N² instead of N leaves, `rev` for the reverse rule. The archive has only the rules that `general_arguments.py` does not settle.

**Shared vertices (Section 7)**

    python3 check_shared.py                               needs networkx
    python3 jumps.py

**The constructions in full**

    python3 theorem1_example.py "ab ba ac bc -> ac ca ab cb"
    python3 theorem1_example.py "ab ac aa -> ab ac bb" star
    python3 mirror_example.py "cd da db -> bd da dc" "<<<."
    python3 mirror_example.py "ab ac da dd dd dd -> ab ad ca cc dd dd" "...<"

**Four edges**

    python3 verify_four.py

`certificates.txt` has the lists for the 799 symmetric rules with four edges that have one. 787 of them have at most eight
edges and were found with the program in `../three`. Six have nine or ten edges, the largest of these came from `grow.cpp`.
Six with 12 or 16 edges were made by hand.
