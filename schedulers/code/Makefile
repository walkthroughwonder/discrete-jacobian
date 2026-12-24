# The C++ programs need nauty (https://pallini.di.uniroma1.it), configured and compiled in the folder NAUTY.
#   make NAUTY=/path/to/nauty
NAUTY ?= nauty
CXXFLAGS = -O3 -march=native -std=c++17 -I$(NAUTY)
OBJ = nauty.o nautil.o naugraph.o schreier.o naurng.o nautinv.o
PROGRAMS = classify halting three/three right3/first_size right3/interfere fair/fair_test
all: $(PROGRAMS)
%: %.cpp graphs.hpp
	$(CXX) $(CXXFLAGS) $< $(addprefix $(NAUTY)/,$(OBJ)) -o $@
clean:
	rm -f $(PROGRAMS)
